"""Direct extraction of the low-dimensional Lean table integers, checked against original source and via orbit DAG."""
from inventories import base
from math import comb,prod
from zipfile import ZipFile
from io import BytesIO
from pathlib import Path
from hashlib import sha256
from collections import Counter,defaultdict
import gzip,json,re,ast
assert __debug__
lean=base/'lean'
packed=json.load(gzip.open(base/'finite/Barritz-data.json.gz'))
archive=Path('tmp/barritz-v3.zip')
# Site archive can be supplied for provenance. Mathematical checks never use its code.
if archive.is_file():
 v3=ZipFile(archive)
 v2=ZipFile(BytesIO(v3.read('baseline/Furedi_Through_50_V2_Support.zip')))
 for name,d in packed.items():
  raw=(v3 if name.startswith('n51/') else v2).read(name)
  assert sha256(raw).hexdigest()==d['member_sha256']
  orig=json.loads(raw)
  assert all(orig[k]==v for k,v in d['data'].items())
 print('Public V3 archive and embedded V2 selected members match:',len(packed),'SHA256',sha256(archive.read_bytes()).hexdigest())
def data(name):return packed[name]['data']
stats=Counter()
for ns,ls in re.findall(r'theorem balancedMin_(\d+) .*?apply Explicit\.balanced\s+(\[.*?\])\s+decide', (lean/'GFiniteSmall.lean').read_text(),re.S):
 n=int(ns);rows=ast.literal_eval(ls)
 assert sorted(rows)==sorted(data('through48/certificates/chains_'+ns+'.json')['chains'])
 W=comb(n,n//2); k,r=divmod(2**n,W)
 assert len(rows)==W and [len(v) for v in rows]==[k+1]*r+[k]*(W-r)
 assert sorted(a for v in rows for a in v)==list(range(2**n))
 assert all(a!=b and a&b==a for row in rows for a,b in zip(row,row[1:]))
 stats['points']+=2**n
def tables():
 for file in ['Nine','ThirtyOne','FortyOne']:
  raw=(lean/f'GFinite{file}.lean').read_text()
  for blocks,lo,hi,xs in re.findall(r'apply Transport.Packed.sound (\[[0-9, ]+\])\s+(0x\w+)\s+(0x\w+)\s+(\[.*?\])\s+decide',raw,re.S):
   yield ast.literal_eval(blocks),int(lo,16),int(hi,16),ast.literal_eval(xs)
 pages=''.join((lean/f'GFiniteFiftyOne{a}.lean').read_text() for a in ['A','B','C',''])
 blocks=ast.literal_eval(re.search(r'def blocks .*?:= (\[.*?\])',pages)[1])
 lo,hi=[int(re.search('def '+name+' .*?:= (0x\\w+)',pages)[1],16) for name in ('lo','hi')]
 arrays=re.findall(r'apply checked\s+(\[.*?\])\s+decide',pages,re.S)
 assert len(arrays)==61
 yield blocks,lo,hi,[x for arr in arrays for x in ast.literal_eval(arr)]
def audit(g,lo,hi,xs):
 n=sum(g); m=n//2;W=comb(n,m);k,r=divmod(2**n,W)
 count=prod(b+1 for b in g)
 def coord(i):
  if not i:return None
  v=i-1;t=[]
  for b in g:
   v,z=divmod(v,b+1)
   t.append(z)
  assert not v
  return tuple(t)
 def complement(c):return None if c==None else tuple(b-t for b,t in zip(g,c))
 classes={i:coord(i) for i in range(count+1)}
 mass={i:(W if i==0 else prod(comb(b,x) for b,x in zip(g,c))) for i,c in classes.items()}
 lo={i:(lo>>(4*(i-1)))&15 for i in range(1,count+1)}
 hi={i:(hi>>(4*(i-1)))&15 for i in range(1,count+1)}
 prec=defaultdict(set)
 ins=Counter();outs=Counter();lower=[];upper=[];middle=[]
 for word in xs:
  x=word&65535;y=(word>>16)&65535;w=word>>32
  assert w>0 and x!=y
  if x and y:
   assert all(a<=b for a,b in zip(classes[x],classes[y]))
   assert lo[y]<=lo[x]+1<=hi[x]+1<=hi[y]
  elif y:assert lo[y]<=1<=hi[y]
  else:assert k<=lo[x]<=hi[x]<=k+1
  prec[y].add(x);ins[y]+=w;outs[x]+=w
  if y and sum(classes[y])<=m:lower.append((classes[y],classes[x],w))
  elif x and sum(classes[x])>m:upper.append((complement(classes[x]),complement(classes[y]),w))
  else:
   assert x and y and sum(classes[x])==m and sum(classes[y])==m+1
   middle.append((x,y,w))
 assert mass==ins==outs and sum(mass.values())==W+2**n<2**(n+2)
 # compute entire support of reachable lengths, independent of prefix annotation.
 poss={0:{0}}
 for i in sorted(range(1,count+1),key=lambda i:sum(classes[i])):
  poss[i]={q+1 for x in prec[i] for q in poss[x]}
  assert lo[i]==min(poss[i]) and hi[i]==max(poss[i])
 allfinal={u for x in prec[0] for u in poss[x]}
 assert allfinal<={k,k+1}
 assert Counter(lower)==Counter(upper)
 def marker(r,z):
  v=tuple((z>>j)&1 for j in range(len(g)-1))
  return v+(r-sum(v),)
 if n<49:
  name=next(s for s in packed if 'quotient_' in s and re.search(r'_'+str(n)+r'(_four)?\.json$',s))
  src=data(name)
  assert src['marked']==len(g)-1 and g[:-1]==[1]*src['marked']
  original=[(marker(*x[1]),None if y=='sink' else marker(*y[1]),w) for x,y,w in src['flow'] if x[0]=='out']
 else:
  if n==49:
   classes=[marker(i,j) for i,j,_ in data('lift/certificate/inputs/geometry.json')['vertices']]+[None]
   arcs=data('lift/certificate/candidate.json')['flow']
  else:
   src=data('n51/FINAL_FULL_WITNESS.json')
   assert src['groups']==g
   classes=list(map(tuple,src['classes']))+[None];arcs=src['flow']
  original=[(classes[x],classes[y],w) for x,y,w in arcs]
 assert Counter(lower)==Counter(original)
 print('n',n,'classes',count,'edges',len(xs),'lengths',sorted(allfinal))
 stats['low']+=len(lower);stats['high']+=len(upper);stats['middle']+=len(middle)
 stats['total arcs']+=len(xs);stats['orbits']+=count;stats['flow dimensions']+=1
for row in tables():audit(*row)
print(stats)
assert stats['points']==171 and stats['total arcs']==40446 and stats['low']==19739 and stats['middle']==968
