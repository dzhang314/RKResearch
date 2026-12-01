from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
heads=('star','arithmetic')
rows=[('sdirk-eight-silent-one-nine-site-pade', 'README.md', '9a45d2869a84026046ec862fead2964cef1008748738a92e6a072e3b1cdd4df7'), ('sdirk-eight-low-reverse-degree-quartic-weight-independent-eighth', 'SOURCE-SHA256SUMS', 'd023548ba2aab0100e0170b1209cedc1e1de9b56eaa4345fec44f77699f09c7b'), ('sdirk-eight-affine-reverse-marked-gauss-quartic-excluded', 'SOURCE-SHA256SUMS', '372d68dd6c418ec28e6a94ca2114cc8daddf964ee87b64c70407b4304e12a6c1'), ('sdirk-eight-affine-reverse-coprime-quartic-terminal-gauss-excluded', 'SOURCE-SHA256SUMS', 'bde3bf17e0a81f3ff1b8c27661095da655db41a048b121ca90e268ecde136c84'), ('sdirk-eight-affine-reverse-quartic-all-gauss-star-rear-excluded', 'SOURCE-SHA256SUMS', 'cded0bd9bcfb86d813fb0702f7ff9e3e257030962e24073ecd3c5296ed061f08'), ('sdirk-eight-affine-reverse-quartic-all-gauss-arithmetic-rear-excluded', 'SOURCE-SHA256SUMS', '216ee389bc49d48f53a8c5991f6f6ae60944e3bcb9d4357715cc766d841f09ca'), ('sdirk-eight-clean-front-universal-fifth-clock', 'SOURCE-SHA256SUMS', 'ba7b0f328cf9a8d27422c6144de8930ecd52ef61375766d60f534578163cdd9a'), ('sdirk-eight-nine-active-constant-nonunit-quintic-excluded', 'SOURCE-SHA256SUMS', '931651996972c90d0bfa8210739d2f9302526b2098d1461fa32ddcba230f166e'), ('sdirk-eight-affine-reverse-gauss-free-star-star-excluded', 'SOURCE-SHA256SUMS', '2fbc6cf6d73a08cd62e979d4035afc45b811f47f1382890deb5410e0cc4e8cd1'), ('sdirk-eight-affine-reverse-gauss-free-arithmetic-star-excluded', 'SOURCE-SHA256SUMS', '04ac81d7deab902e6534c8d8457299959b9cfb0b014eca8bc706aa04ee6dd9af'), ('sdirk-eight-affine-reverse-gauss-free-star-arithmetic-excluded', 'SOURCE-SHA256SUMS', '37abb2f4a02cb3a9701de9d0eb63cc480b55733dcd92c00aed2bac8c5e5744b5'), ('sdirk-eight-affine-reverse-gauss-free-arithmetic-arithmetic-excluded', 'SOURCE-SHA256SUMS', '926bcbc45222b9e7f5e8f15e5e8529740d2350a9fc0661a82054ea3c689122a3')]
def main():
 text=(root/'README.md').read_text()
 assert len(rows)==12 and len(set(a for a,b,h in rows))==12
 for name,file,expected in rows:
  assert '../'+name+'/README.md' in text and sha256((root.parent/name/file).read_bytes()).hexdigest()==expected
  print('verified nine-site affine/quartic dependency',name,file,expected)
 expected={'sdirk-eight-affine-reverse-gauss-free-'+a+'-'+b+'-excluded' for a in heads for b in heads}
 assert {a for a,_,_ in rows[-4:]}==expected
 print('four literal geometries; shared T-root, any occupied Gauss root, and true silent eighth separated')
if __name__=='__main__':main()
