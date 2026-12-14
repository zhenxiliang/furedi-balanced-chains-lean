/- Required Notice: Copyright (c) 2026 甄喜亮、胡涵
   https://polyformproject.org/licenses/noncommercial/1.0.0
   Adapted from furedi25-formal/reviews/fresh. The direct comparisons are on complete theorem types, with all binders.
   The free-standing specification is compiled separately from every project module. -/
import Lean.Replay
import Lean.Util.CollectAxioms
open Lean

private def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def extendBy (e : Environment) (mod : String) : IO Environment := do
  let (data, _) ← readModuleData s!"expected/{mod}.olean"
  if mod == "Statements" then
    ensure (data.imports.all fun i => !i.runtimeOnly && (i.module == `Init ||
      i.module.getRoot == `Mathlib)) "project leaked into standalone spec"
  if mod == "Faults" then
    ensure (data.imports.all fun i => !i.runtimeOnly && (i.module == `Init ||
      i.module == `Statements)) "unexpected import in fault suite"
  let mut add : Std.HashMap Name ConstantInfo := {}
  for ci in data.constants do
    if ci.isUnsafe || ci.isPartial then continue
    ensure (!ci.isAxiom && !add.contains ci.name && (e.checked.get.find? ci.name).isNone)
      s!"invalid review declaration {ci.name}"
    add := add.insert ci.name ci
  let next ← (Environment.ofKernelEnv e.toKernelEnv).replay add
  for (name, ci) in add do
    let some got := next.checked.get.find? name | throw (IO.userError s!"missing review declaration {name}")
    ensure (got.type == ci.type && got.value? true == ci.value? true) s!"different replay {name}"
  let deps := (((add.toArray.forM fun p => CollectAxioms.collect p.1).run next).run {}).2
  for a in deps.axioms do
    ensure (#[`propext,`Classical.choice,`Quot.sound].contains a) s!"extra review axiom {a}"
  let mut reached := 0
  for n in deps.visited do
    let some c := next.checked.get.find? n | throw (IO.userError s!"missing review dependency {n}")
    ensure (!c.isUnsafe && !c.isPartial) s!"review runtime dependency {n}"
    reached := reached + 1
  IO.println s!"Review {mod} {add.size} safe, {reached} visited, axioms {deps.axioms}"
  return next

private def same (e : Environment) (n : Name) (spec : Expr) : IO Bool := do
  let some (.thmInfo t) := e.checked.get.find? n | throw (IO.userError s!"not a theorem {n}")
  ensure (t.levelParams.isEmpty && Kernel.isDefEqGuarded e {} t.type spec) s!"wrong type {n}"
  let changed := { t with name := `FreshSpecification, all := [`FreshSpecification], type := spec }
  match e.checked.get.addDeclCore 0 (.thmDecl changed) none with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError s!"proof mismatch {n}")
  return t.type == spec

private def leProof (a b : Nat) : Expr :=
  mkApp2 (mkConst `Nat.le_add_right) (mkRawNatLit a) (mkRawNatLit (b-a))

private def accept (e : Environment) (ty value : Expr) (label : String) (ok : Bool := true) :
    IO Unit := do
  let trial : TheoremVal := {name := `DimensionTrial, levelParams := [], type := ty, value := value}
  match e.checked.get.addDeclCore 0 (.thmDecl trial) none with
  | .ok _ => ensure ok s!"accepted {label}"
  | .error (.appTypeMismatch ..) =>
    ensure (!ok) s!"bad application {label}"
    IO.println s!"PASS rejects {label}"
  | .error err => throw (IO.userError s!"unexpected error {label}: {← err.toMessageData {} |>.toString}")


private def tests : Array (Name × Name) := #[
  (`Furedi.exact_minimum, `Question.ordered),
  (`Furedi.furedi, `Question.distribution),
  (`Furedi.optimal, `Question.best),
  (`Furedi.labeled, `Question.labels),
  (`Furedi.extend_every_matching, `Question.matching),
  (`Furedi.width_lower_bound, `Question.sharp),
  (`Furedi.Inner.central_matching, `Question.available),
  (`Furedi.balancedMin_le_52, `Question.low),
  (`Furedi.compressed_4202, `Question.compact),
  (`Furedi.BalancedMin.even, `Question.even),
  (`Furedi.middle_matching, `Question.medium),
  (`Furedi.tall_matching, `Question.tall)]

private def fault (e : Environment) (name bad : Name) : IO Unit := do
  let k := e.checked.get
  let some (.thmInfo v) := k.find? name | throw (IO.userError s!"no theorem {name}")
  let some (.defnInfo f) := k.find? bad | throw (IO.userError s!"no fault {bad}")
  ensure (v.levelParams.isEmpty && f.levelParams.isEmpty && f.type == mkSort .zero) "open goal"
  match Kernel.check e {} f.value with
  | .ok kind => ensure (kind == mkSort .zero) s!"invalid sort {bad}"
  | _ => throw (IO.userError s!"ill-typed alternate goal {bad}")
  match Kernel.isDefEq e {} v.type f.value with
  | .ok false => pure ()
  | _ => throw (IO.userError s!"failed to distinguish {name} from {bad}")
  let orig := {v with name := `ReviewCopy, all := [`ReviewCopy]}
  ensure ((k.addDeclCore 0 (.thmDecl orig) none).isOk) s!"valid copy rejected {name}"
  match k.addDeclCore 0 (.thmDecl {orig with type := f.value}) none with
  | .error (.declTypeMismatch ..) => IO.println s!"Rejected {name} {bad}"
  | _ => throw (IO.userError s!"expected declaration mismatch for {bad}")

private def individual (e : Environment) (i : Nat) : IO Unit := do
  let n := mkRawNatLit i
  let claim := mkApp (mkConst `Question.enumerated) n
  accept e claim (mkApp (mkConst `Furedi.exact_minimum) n) s!"all {i}"
  accept e claim (mkApp2 (mkConst `Furedi.compressed_4202) n (leProof i 4202)) s!"finite {i}" (i≤4202)
  if i>4202 then return
  let raised := i>0 && i%2==0
  let d := if raised then i-1 else i
  let x := mkRawNatLit d
  let q := mkRawNatLit (d/2)
  let (src,proof) ← if d<53 then do
    let name := Name.str `Furedi ("balancedMin_"++toString d)
    pure (name,mkConst name)
  else do
    let (src,entry) ← if d<121 then do
      let name := Name.str `Furedi.Outer ("small"++toString d)
      let bound := Name.str `Furedi.Outer ("bound"++toString d)
      let cut := mkRawNatLit (d/2-(if d≤61 then 4 else if d≤89 then 5 else 6))
      let z := mkAppN (mkConst `Furedi.Outer.ValidSmall.solved) #[x,q,cut,mkConst name,mkConst bound]
      pure (name,z)
    else do
      let name := Name.str `Furedi.Outer.FiniteTable ("dim"++toString d)
      pure (name,mkConst name)
    let solved := mkApp (mkConst `Furedi.Outer.FiniteTable.Solved) x
    accept e solved entry s!"individual table {d}"
    pure (src,mkApp2 (mkConst `Furedi.Outer.FiniteTable.Solved.minimum) x entry)
  let full := if raised then mkApp2 (mkConst `Furedi.BalancedMin.even) q proof else proof
  accept e claim full s!"route {i}"
  IO.println s!"Dimension {i} {src} doubled={raised}"

private def central (e : Environment) (i : Nat) : IO Unit := do
  let n := mkRawNatLit i
  let m := mkRawNatLit (i/2)
  let refl := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Nat) n
  let ty := mkApp2 (mkConst `Question.pin) n m
  let pf := mkAppN (mkConst `Furedi.extend_every_matching) #[n,m,leProof 53 i,refl]
  let valid := i≥53 && i%2==1
  accept e ty pf s!"matching {i}" valid
  if valid then IO.println s!"Matching {i}"

private def reconstructions (e : Environment) : IO Unit := do
  for (n,goal) in #[(`Independent.independent,`Question.ordered),
                     (`Independent.rawLabels,`Question.rawMatching)] do
    discard <| same e n (mkConst goal)
  for n in #[`Independent.independent,`Independent.rawLabels,`Independent.onAllGrounds] do
    let some (.thmInfo _) := e.checked.get.find? n | throw (IO.userError "missing alternate proof")
    let scan := (((CollectAxioms.collect n).run e).run {}).2
    let forbidden := #[`Furedi.furedi,`Furedi.labeled,`Furedi.optimal,`Furedi.extend_every_matching,
      `Furedi.all_checks,`Furedi.exact_minimum,`Furedi.all_from_strips,`Furedi.by_strips,
      `Furedi.central_from_53,`Furedi.balancedMin_iff_large_odd,`Furedi.compressed_4202,
      `Furedi.Outer.extend_low,`Furedi.Outer.extend_by_half,`Furedi.raw_family,`Furedi.Partitions.family]
    for dep in forbidden do ensure (!scan.visited.contains dep) s!"unexpected use {n} {dep}"
    for dep in #[`Furedi.Outer.smallByHalf, `Furedi.Outer.boundByHalf,
                 `Furedi.Outer.FiniteTable.all_by_half, `Furedi.Inner.central_matching,
                 `Furedi.Outer.Design.Middle.complete, `Furedi.Outer.Design.Panels.Map.all_panels,
                 `Furedi.Outer.Design.Chart.high_central] do
      ensure (scan.visited.contains dep) s!"unreached bridge {n} {dep}"
    if n != `Independent.rawLabels then
      for dep in #[`Furedi.balancedMin_0,`Furedi.balancedMin_odd_le_51,`Furedi.BalancedMin.even] do
        ensure (scan.visited.contains dep) s!"missing small case {n} {dep}"
    IO.println s!"Bridge {n} exclusions={forbidden.size} axioms={scan.axioms}"
  for n in #[`Independent.noncanonical,`Independent.zero,`Independent.twoFull,
             `Independent.jumpNeeded,`Independent.complementImpossible] do
    let some (.thmInfo _) := e.checked.get.find? n | throw (IO.userError s!"missing instance {n}")
    IO.println s!"Instance {n}"

private def worker : IO Unit := do
  let base ← importModules #[{module := `Furedi}] {} (trustLevel := 0) (loadExts := false)
  ensure (!base.header.moduleNames.contains `ProofAudit) "self-audit imported by main"
  let spec ← extendBy base "Statements"
  let proof ← extendBy spec "Bridges"
  let e ← extendBy proof "Faults"
  for (n,target) in #[(`Furedi.W,`Question.w),(`Furedi.Nu,`Question.size),
                      (`Furedi.lev,`Question.level),(`Furedi.BalancedMin,`Question.enumerated)] do
    let some (.defnInfo a) := base.checked.get.find? n | throw (IO.userError s!"no definition {n}")
    let some (.defnInfo b) := spec.checked.get.find? target | throw (IO.userError s!"no spec {target}")
    ensure (a.levelParams.isEmpty && b.levelParams.isEmpty &&
      Kernel.isDefEqGuarded e {} a.type b.type && Kernel.isDefEqGuarded e {} a.value b.value)
      s!"definition mismatch {n}"
    IO.println s!"Definition {n} {target} alphaEqual={a.value == b.value}"
  for (n,expected) in tests do
    let some (.defnInfo d) := e.checked.get.find? expected | throw (IO.userError s!"no spec {expected}")
    ensure (d.type == mkSort .zero && d.levelParams.isEmpty) "not a closed proposition"
    let exactType ← same e n d.value
    IO.println s!"Type {n} {expected} alphaEqual={exactType}"
  reconstructions e
  let changes ← IO.FS.lines "faults.txt"
  ensure (changes.size==64) "incomplete variants"
  for row in changes do
    let [n,x] := row.splitOn " " | throw (IO.userError "bad variant index")
    fault e n.toName x.toName
  for i in [:4204] do individual e i
  for i in [51,52,54,120,4202,4204] do central e i
  for m in [26:2102] do central e (2*m+1)
  for i in [4279,4281,407435,407437,254647907,254647909] do central e i
  IO.println "PASS"

def main : IO Unit := do
  let task ← IO.asTask worker Task.Priority.dedicated
  IO.ofExcept task.get
