
# Pass the executable compiled from stillinger-high-a-block-verifier.cpp.
import concurrent.futures as cf
import subprocess
from sys import argv
exe=argv[1]
def test(t):
 a,b,goal=t
 r=subprocess.run([exe,str(a),str(b),str(goal),"12","35"],check=True,capture_output=True,text=True)
 lines=r.stdout.splitlines()
 assert lines[-1]==f"PASS [{a},{b}] local floor {goal}",r.stdout
 assert [s.split()[0] for s in lines[:-1]]==["000","001","010","011","101","111"],r.stdout
 return [int(s.split()[2]) for s in lines[:-1]],sum(int(s.split()[4]) for s in lines[:-1])
cases=[
 (1145000000,1205000000,479950000000,[31738,45828,36438,223392,97064,1256438],791670),
 (1205000000,1315000000,479350000000,[29648,54916,58068,607080,199906,6403236],3571224),
]
for a,b,goal,node_counts,leaf_count in cases:
 assert (b-a)%500000==0
 slabs=[(x,x+500000,goal) for x in range(a,b,500000)]
 with cf.ThreadPoolExecutor(max_workers=4) as pool:
  rows=list(pool.map(test,slabs))
 assert [sum(row[0][i] for row in rows) for i in range(6)]==node_counts
 assert sum(row[1] for row in rows)==leaf_count
 print(f"PASS {len(rows)} closed slabs covering [{a},{b}], {leaf_count} accepted cells")
