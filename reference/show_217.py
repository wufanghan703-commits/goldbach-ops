import re
t = open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\bilinear.txt", encoding="utf-8").read()
flat = re.sub(r"\s+", " ", t)
for key in ["(2.17)", "(2.18)", "(2.20)", "2.17", "2.18", "2.20"]:
    for m in re.finditer(re.escape(key), flat):
        i = m.start()
        print("---", key, "at", i)
        print(flat[max(0,i-300):i+500])
        print()
        break