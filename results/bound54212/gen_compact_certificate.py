#!/usr/bin/env python3
"""Scratch compact certificate encoder; theorem semantics remain kernel checked."""
import importlib.util,json,re,sys
from pathlib import Path
source=Path(sys.argv[1])
cap=int(sys.argv[2])
spec=importlib.util.spec_from_file_location('certificate_source',source)
m=importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
cert,info,seq=m.make(cap)
cert=cert.replace('namespace Bound54212Check\n\n','namespace Bound54212Check\n\nabbrev bad (k : ℕ) (ws : List W) : Prop :=\n  ¬ Bound54212Live.live basicOps goal k ws.toFinset\nabbrev ns := not_live_of_search\nabbrev np := not_live_of_successors\n\n',1)
cert,count=re.subn(r'lemma (s\d+_bad) : ¬ Bound54212Live.live basicOps goal (\d+) (s\d+)\.toFinset := by',r'lemma \1 : bad \2 \3 := by',cert)
assert count==info['nodes']
cert=cert.replace('  exact not_live_of_search ', '  exact ns ').replace('  apply not_live_of_successors ', '  apply np ').replace(', ', ',')
info['uncompacted_bytes']=info['bytes']
info['bytes']=len(cert.encode())
print(json.dumps(info),file=sys.stderr)
print(cert,end='')
