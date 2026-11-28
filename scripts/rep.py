"""Replace text in a file: rep.py TARGET OLDFILE NEWFILE (OLD/NEW read from files; OLD must occur exactly once).
With OLDFILE = '-' the NEW text is appended."""
import sys
t, o, n = sys.argv[1:4]
s = open(t).read()
new = open(n).read()
if o == '-':
    s = s + new
else:
    old = open(o).read()
    c = s.count(old)
    if c != 1:
        sys.exit(f"old text occurs {c} times")
    s = s.replace(old, new)
open(t, 'w').write(s)
print("ok")
