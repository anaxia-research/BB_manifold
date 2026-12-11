"""Pad each panel with white to the common aspect ratio W:H = 1.1 so that the four panels fill equal cells."""
import sys
from PIL import Image
AR = 1.1
for p in sys.argv[1:]:
    im = Image.open(p).convert('RGB'); w, h = im.size
    if w / h < AR: W, H = int(round(h * AR)), h
    else: W, H = w, int(round(w / AR))
    out = Image.new('RGB', (W, H), 'white'); out.paste(im, ((W - w) // 2, (H - h) // 2)); out.save(p)
    print(p, (w, h), '->', (W, H))
