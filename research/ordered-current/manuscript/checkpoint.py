"""Commit research certificates atomically; never replace a prior file."""
import os,tempfile
from pathlib import Path
def put(path,contents):
    path=Path(path)
    if path.exists():
        if path.read_text()==contents:return
        raise FileExistsError(f'preserving existing {path}; use a new run directory')
    with tempfile.NamedTemporaryFile(mode='w',encoding='utf-8',dir=path.parent,prefix='.candidate-',delete=False) as f:
        f.write(contents);f.flush();os.fsync(f.fileno())
    tmp=Path(f.name)
    try:
        os.link(tmp,path)
        d=os.open(path.parent,os.O_RDONLY|os.O_DIRECTORY)
        try:os.fsync(d)
        finally:os.close(d)
    finally:tmp.unlink(missing_ok=True)
