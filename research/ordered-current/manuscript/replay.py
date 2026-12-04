"""Cumulative self-contained exact arithmetic replay. No network, LP, or NumPy."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import os,sys,gc
from fourcurrent import bounds
from bridge import audit
from slopes import work
import audit as anchor
import paircheck
def replay():
    assert __debug__;p=Path(__file__).resolve().parent;os.chdir(p)
    assert work(8,'up',False)==(F(104,75),F(52,75))
    assert work(10,'down',False)==(F(357572,257935),F(1,2))
    const=bounds('fourbox-8.json','gapbox-14.json');threshold=const[0]
    gaps=audit(2,None,True,const,True)
    ct=Counter()
    for n,k,up in gaps:
        f=p/f'anchor-{n}-{k}.json';g=p/f'hyb-{n}-{k}.json'
        if f.is_file():
            sn,sk,su,_=anchor.verify(f);assert (sn,sk,su)==(n,k,up);ct['anchor']+=1
            print('integer anchor comparison PASS',n,k,flush=True)
        else:
            assert g.is_file() and paircheck.verify(g,True)==(n,k);ct['pair']+=1
        anchor.shapes.cache_clear();paircheck.partitions.cache_clear();gc.collect()
    assert sum(ct.values())==len(gaps)
    print('Arithmetic coverage PASS: order 1 trivial;',threshold*(threshold-1)//2-(threshold-1),
          'adjacent pairs through',threshold-1,'including',dict(ct),
          '; analytic tail starts at',threshold,'; no missing pairs.',flush=True)
if __name__=='__main__':replay()
