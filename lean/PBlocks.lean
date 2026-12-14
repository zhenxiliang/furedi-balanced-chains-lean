import PCase000
import PCase001
import PCase002
import PCase003
import PCase004
import PCase005
import PCase006
import PCase007
import PCase008
import PCase009
import PCase010
import PCase011
import PCase012
import PCase013
import PCase014
import PCase015
import PCase016
import PCase017
import PCase018
import PCase019
import PCase020

namespace Furedi.Outer.Design.Panels.Map

theorem all_panels : Bridge 400 9999 :=
  (chain (chain (cover (link PCase000_pass PCase001_pass) (link PCase002_pass PCase003_pass)) (chain (cover (link PCase004_pass PCase005_pass) (link PCase006_pass PCase007_pass)) (cover (link PCase008_pass PCase009_pass) (link PCase010_pass PCase011_pass)))) (chain (chain (cover PCase012_pass (link PCase013_pass PCase014_pass)) (cover PCase015_pass PCase016_pass)) (chain (cover PCase017_pass PCase018_pass) (cover PCase019_pass PCase020_pass))))

end Furedi.Outer.Design.Panels.Map
