import sys
sys.path.insert(0, r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\pylibs")
from pypdf import PdfReader
r = PdfReader(r"D:\CR400BF-5033\Documents\bilinear.pdf")
print("pages:", len(r.pages))
txt = []
for i, p in enumerate(r.pages):
    t = p.extract_text() or ""
    txt.append(f"\n===== page {i+1} =====\n" + t)
out = "".join(txt)
open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\bilinear.txt", "w", encoding="utf-8").write(out)
print("chars:", len(out))
print(out[:1800])