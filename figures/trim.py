import sys
from PIL import Image, ImageChops
for p in sys.argv[1:]:
    im = Image.open(p).convert('RGB'); bg = Image.new('RGB', im.size, im.getpixel((2, 2)))
    box = ImageChops.difference(im, bg).point(lambda x: 255 if x > 12 else 0).getbbox()
    pad = 40; box = (max(0, box[0] - pad), max(0, box[1] - pad), min(im.width, box[2] + pad), min(im.height, box[3] + pad))
    im.crop(box).save(p); print(p, im.size, '->', (box[2] - box[0], box[3] - box[1]))
