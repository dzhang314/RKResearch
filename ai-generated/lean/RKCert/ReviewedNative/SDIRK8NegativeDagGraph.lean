module

public import RKCert.ReviewedNative.SDIRK8NegativeLiteralTraceCircuit

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.Dag
open RKResearch.Certified.IntegerPolyRootReplay.Kronecker

def c0000 : Circuit := .atom [2]

def c0001 : Circuit := .atom [1]

def c0002 : Circuit := .y

def c0003 : Circuit := .mul c0000 c0002

def c0004 : Circuit := .add c0001 c0003

def c0005 : Circuit := .mul c0001 c0002

def c0006 : Circuit := .mul c0005 c0002

def c0007 : Circuit := .sub c0004 c0006

def c0008 : Circuit := .atom [0]

def c0009 : Circuit := .sub c0008 c0007

def c0010 : Circuit := .atom [4]

def c0011 : Circuit := .mul c0006 c0002

def c0012 : Circuit := .mul c0010 c0011

def c0013 : Circuit := .atom [12]

def c0014 : Circuit := .mul c0013 c0006

def c0015 : Circuit := .sub c0012 c0014

def c0016 : Circuit := .atom [3]

def c0017 : Circuit := .mul c0016 c0002

def c0018 : Circuit := .add c0015 c0017

def c0019 : Circuit := .add c0018 c0000

def c0020 : Circuit := .mul c0009 c0019

def c0021 : Circuit := .mul c0001 c0020

def c0022 : Circuit := .mul c0021 c0020

def c0023 : Circuit := .mul c0007 c0022

def c0024 : Circuit := .mul c0010 c0002

def c0025 : Circuit := .sub c0000 c0002

def c0026 : Circuit := .mul c0007 c0025

def c0027 : Circuit := .sub c0024 c0026

def c0028 : Circuit := .mul c0027 c0007

def c0029 : Circuit := .mul c0028 c0020

def c0030 : Circuit := .mul c0029 c0007

def c0031 : Circuit := .mul c0000 c0030

def c0032 : Circuit := .sub c0023 c0031

def c0033 : Circuit := .add c0032 c0029

def c0034 : Circuit := .mul c0001 c0001

def c0035 : Circuit := .mul c0034 c0001

def c0036 : Circuit := .mul c0033 c0035

def c0037 : Circuit := .atom [0,1]

def c0038 : Circuit := .mul c0037 c0002

def c0039 : Circuit := .mul c0001 c0038

def c0040 : Circuit := .mul c0039 c0038

def c0041 : Circuit := .mul c0000 c0040

def c0042 : Circuit := .mul c0041 c0029

def c0043 : Circuit := .atom [-20]

def c0044 : Circuit := .mul c0043 c0037

def c0045 : Circuit := .atom [90]

def c0046 : Circuit := .mul c0001 c0037

def c0047 : Circuit := .add c0046 c0008

def c0048 : Circuit := .mul c0047 c0037

def c0049 : Circuit := .mul c0046 c0037

def c0050 : Circuit := .add c0049 c0008

def c0051 : Circuit := .add c0048 c0050

def c0052 : Circuit := .mul c0045 c0051

def c0053 : Circuit := .add c0044 c0052

def c0054 : Circuit := .atom [-140]

def c0055 : Circuit := .add c0048 c0008

def c0056 : Circuit := .mul c0055 c0037

def c0057 : Circuit := .mul c0051 c0037

def c0058 : Circuit := .add c0057 c0008

def c0059 : Circuit := .add c0056 c0058

def c0060 : Circuit := .mul c0054 c0059

def c0061 : Circuit := .add c0053 c0060

def c0062 : Circuit := .atom [70]

def c0063 : Circuit := .add c0056 c0008

def c0064 : Circuit := .mul c0063 c0037

def c0065 : Circuit := .mul c0059 c0037

def c0066 : Circuit := .add c0065 c0008

def c0067 : Circuit := .add c0064 c0066

def c0068 : Circuit := .mul c0062 c0067

def c0069 : Circuit := .add c0061 c0068

def c0070 : Circuit := .mul c0011 c0002

def c0071 : Circuit := .mul c0070 c0002

def c0072 : Circuit := .atom [6]

def c0073 : Circuit := .mul c0072 c0070

def c0074 : Circuit := .sub c0071 c0073

def c0075 : Circuit := .atom [8]

def c0076 : Circuit := .mul c0075 c0011

def c0077 : Circuit := .add c0074 c0076

def c0078 : Circuit := .mul c0075 c0006

def c0079 : Circuit := .add c0077 c0078

def c0080 : Circuit := .sub c0079 c0017

def c0081 : Circuit := .sub c0080 c0000

def c0082 : Circuit := .mul c0069 c0081

def c0083 : Circuit := .mul c0045 c0049

def c0084 : Circuit := .mul c0049 c0037

def c0085 : Circuit := .add c0084 c0008

def c0086 : Circuit := .add c0057 c0085

def c0087 : Circuit := .mul c0054 c0086

def c0088 : Circuit := .add c0083 c0087

def c0089 : Circuit := .mul c0086 c0037

def c0090 : Circuit := .add c0089 c0008

def c0091 : Circuit := .add c0065 c0090

def c0092 : Circuit := .mul c0062 c0091

def c0093 : Circuit := .add c0088 c0092

def c0094 : Circuit := .sub c0002 c0000

def c0095 : Circuit := .mul c0094 c0007

def c0096 : Circuit := .mul c0010 c0006

def c0097 : Circuit := .add c0096 c0002

def c0098 : Circuit := .sub c0097 c0000

def c0099 : Circuit := .mul c0095 c0098

def c0100 : Circuit := .mul c0093 c0099

def c0101 : Circuit := .add c0100 c0008

def c0102 : Circuit := .add c0082 c0101

def c0103 : Circuit := .mul c0102 c0081

def c0104 : Circuit := .mul c0093 c0081

def c0105 : Circuit := .mul c0054 c0084

def c0106 : Circuit := .mul c0084 c0037

def c0107 : Circuit := .add c0106 c0008

def c0108 : Circuit := .add c0089 c0107

def c0109 : Circuit := .mul c0062 c0108

def c0110 : Circuit := .add c0105 c0109

def c0111 : Circuit := .mul c0110 c0099

def c0112 : Circuit := .add c0111 c0008

def c0113 : Circuit := .add c0104 c0112

def c0114 : Circuit := .mul c0113 c0099

def c0115 : Circuit := .add c0114 c0008

def c0116 : Circuit := .add c0103 c0115

def c0117 : Circuit := .mul c0042 c0116

def c0118 : Circuit := .atom [-1]

def c0119 : Circuit := .atom [20]

def c0120 : Circuit := .mul c0119 c0037

def c0121 : Circuit := .sub c0001 c0120

def c0122 : Circuit := .add c0121 c0083

def c0123 : Circuit := .atom [140]

def c0124 : Circuit := .mul c0123 c0084

def c0125 : Circuit := .sub c0122 c0124

def c0126 : Circuit := .mul c0062 c0106

def c0127 : Circuit := .add c0125 c0126

def c0128 : Circuit := .mul c0029 c0127

def c0129 : Circuit := .mul c0000 c0128

def c0130 : Circuit := .mul c0129 c0040

def c0131 : Circuit := .mul c0027 c0020

def c0132 : Circuit := .add c0037 c0038

def c0133 : Circuit := .mul c0119 c0132

def c0134 : Circuit := .sub c0001 c0133

def c0135 : Circuit := .mul c0001 c0132

def c0136 : Circuit := .mul c0135 c0132

def c0137 : Circuit := .mul c0045 c0136

def c0138 : Circuit := .add c0134 c0137

def c0139 : Circuit := .mul c0136 c0132

def c0140 : Circuit := .mul c0123 c0139

def c0141 : Circuit := .sub c0138 c0140

def c0142 : Circuit := .mul c0139 c0132

def c0143 : Circuit := .mul c0062 c0142

def c0144 : Circuit := .add c0141 c0143

def c0145 : Circuit := .mul c0131 c0144

def c0146 : Circuit := .mul c0010 c0145

def c0147 : Circuit := .mul c0016 c0128

def c0148 : Circuit := .sub c0146 c0147

def c0149 : Circuit := .mul c0001 c0027

def c0150 : Circuit := .mul c0149 c0027

def c0151 : Circuit := .mul c0150 c0007

def c0152 : Circuit := .mul c0000 c0038

def c0153 : Circuit := .add c0037 c0152

def c0154 : Circuit := .mul c0119 c0153

def c0155 : Circuit := .sub c0001 c0154

def c0156 : Circuit := .mul c0001 c0153

def c0157 : Circuit := .mul c0156 c0153

def c0158 : Circuit := .mul c0045 c0157

def c0159 : Circuit := .add c0155 c0158

def c0160 : Circuit := .mul c0157 c0153

def c0161 : Circuit := .mul c0123 c0160

def c0162 : Circuit := .sub c0159 c0161

def c0163 : Circuit := .mul c0160 c0153

def c0164 : Circuit := .mul c0062 c0163

def c0165 : Circuit := .add c0162 c0164

def c0166 : Circuit := .mul c0151 c0165

def c0167 : Circuit := .sub c0148 c0166

def c0168 : Circuit := .mul c0167 c0038

def c0169 : Circuit := .sub c0008 c0037

def c0170 : Circuit := .mul c0168 c0169

def c0171 : Circuit := .add c0130 c0170

def c0172 : Circuit := .mul c0000 c0145

def c0173 : Circuit := .sub c0166 c0172

def c0174 : Circuit := .add c0173 c0128

def c0175 : Circuit := .mul c0001 c0169

def c0176 : Circuit := .mul c0175 c0169

def c0177 : Circuit := .mul c0174 c0176

def c0178 : Circuit := .add c0171 c0177

def c0179 : Circuit := .mul c0168 c0001

def c0180 : Circuit := .mul c0000 c0174

def c0181 : Circuit := .mul c0180 c0169

def c0182 : Circuit := .mul c0181 c0001

def c0183 : Circuit := .add c0179 c0182

def c0184 : Circuit := .mul c0183 c0037

def c0185 : Circuit := .add c0178 c0184

def c0186 : Circuit := .mul c0174 c0035

def c0187 : Circuit := .mul c0186 c0055

def c0188 : Circuit := .add c0185 c0187

def c0189 : Circuit := .atom [-3]

def c0190 : Circuit := .mul c0189 c0002

def c0191 : Circuit := .mul c0190 c0094

def c0192 : Circuit := .sub c0003 c0001

def c0193 : Circuit := .mul c0191 c0192

def c0194 : Circuit := .mul c0007 c0193

def c0195 : Circuit := .mul c0188 c0194

def c0196 : Circuit := .mul c0186 c0051

def c0197 : Circuit := .add c0184 c0196

def c0198 : Circuit := .sub c0002 c0001

def c0199 : Circuit := .mul c0016 c0198

def c0200 : Circuit := .add c0006 c0017

def c0201 : Circuit := .sub c0200 c0000

def c0202 : Circuit := .mul c0199 c0201

def c0203 : Circuit := .mul c0007 c0202

def c0204 : Circuit := .mul c0197 c0203

def c0205 : Circuit := .mul c0186 c0049

def c0206 : Circuit := .mul c0094 c0098

def c0207 : Circuit := .mul c0007 c0206

def c0208 : Circuit := .mul c0205 c0207

def c0209 : Circuit := .add c0208 c0008

def c0210 : Circuit := .add c0204 c0209

def c0211 : Circuit := .add c0195 c0210

def c0212 : Circuit := .mul c0211 c0081

def c0213 : Circuit := .mul c0001 c0198

def c0214 : Circuit := .mul c0213 c0198

def c0215 : Circuit := .mul c0094 c0214

def c0216 : Circuit := .mul c0007 c0215

def c0217 : Circuit := .mul c0188 c0216

def c0218 : Circuit := .mul c0197 c0194

def c0219 : Circuit := .mul c0205 c0203

def c0220 : Circuit := .add c0218 c0219

def c0221 : Circuit := .add c0217 c0220

def c0222 : Circuit := .mul c0221 c0099

def c0223 : Circuit := .add c0222 c0008

def c0224 : Circuit := .add c0212 c0223

def c0225 : Circuit := .mul c0118 c0224

def c0226 : Circuit := .add c0117 c0225

def c0227 : Circuit := .mul c0113 c0081

def c0228 : Circuit := .mul c0110 c0081

def c0229 : Circuit := .mul c0126 c0099

def c0230 : Circuit := .add c0229 c0008

def c0231 : Circuit := .add c0228 c0230

def c0232 : Circuit := .mul c0231 c0099

def c0233 : Circuit := .add c0232 c0008

def c0234 : Circuit := .add c0227 c0233

def c0235 : Circuit := .mul c0042 c0234

def c0236 : Circuit := .mul c0221 c0081

def c0237 : Circuit := .mul c0197 c0216

def c0238 : Circuit := .mul c0205 c0194

def c0239 : Circuit := .add c0237 c0238

def c0240 : Circuit := .mul c0239 c0099

def c0241 : Circuit := .add c0240 c0008

def c0242 : Circuit := .add c0236 c0241

def c0243 : Circuit := .mul c0118 c0242

def c0244 : Circuit := .add c0235 c0243

def c0245 : Circuit := .mul c0231 c0081

def c0246 : Circuit := .mul c0126 c0081

def c0247 : Circuit := .mul c0246 c0099

def c0248 : Circuit := .add c0247 c0008

def c0249 : Circuit := .add c0245 c0248

def c0250 : Circuit := .mul c0042 c0249

def c0251 : Circuit := .mul c0239 c0081

def c0252 : Circuit := .mul c0205 c0216

def c0253 : Circuit := .mul c0252 c0099

def c0254 : Circuit := .add c0253 c0008

def c0255 : Circuit := .add c0251 c0254

def c0256 : Circuit := .mul c0118 c0255

def c0257 : Circuit := .add c0250 c0256

def c0258 : Circuit := .mul c0246 c0081

def c0259 : Circuit := .mul c0042 c0258

def c0260 : Circuit := .mul c0252 c0081

def c0261 : Circuit := .mul c0118 c0260

def c0262 : Circuit := .add c0259 c0261

def c0263 : Circuit := .mul c0008 c0262

def c0264 : Circuit := .add c0257 c0263

def c0265 : Circuit := .mul c0008 c0264

def c0266 : Circuit := .add c0244 c0265

def c0267 : Circuit := .mul c0008 c0266

def c0268 : Circuit := .add c0226 c0267

def c0269 : Circuit := .mul c0002 c0262

def c0270 : Circuit := .add c0264 c0269

def c0271 : Circuit := .mul c0002 c0270

def c0272 : Circuit := .add c0266 c0271

def c0273 : Circuit := .mul c0002 c0272

def c0274 : Circuit := .add c0268 c0273

def c0275 : Circuit := .mul c0003 c0262

def c0276 : Circuit := .add c0270 c0275

def c0277 : Circuit := .mul c0003 c0276

def c0278 : Circuit := .add c0272 c0277

def c0279 : Circuit := .mul c0003 c0278

def c0280 : Circuit := .add c0274 c0279

def c0281 : Circuit := .mul c0036 c0280

def c0282 : Circuit := .mul c0000 c0029

def c0283 : Circuit := .mul c0282 c0040

def c0284 : Circuit := .mul c0010 c0030

def c0285 : Circuit := .mul c0016 c0029

def c0286 : Circuit := .sub c0284 c0285

def c0287 : Circuit := .sub c0286 c0023

def c0288 : Circuit := .mul c0287 c0038

def c0289 : Circuit := .mul c0288 c0169

def c0290 : Circuit := .add c0283 c0289

def c0291 : Circuit := .mul c0033 c0176

def c0292 : Circuit := .add c0290 c0291

def c0293 : Circuit := .mul c0288 c0001

def c0294 : Circuit := .mul c0000 c0033

def c0295 : Circuit := .mul c0294 c0169

def c0296 : Circuit := .mul c0295 c0001

def c0297 : Circuit := .add c0293 c0296

def c0298 : Circuit := .mul c0297 c0037

def c0299 : Circuit := .add c0292 c0298

def c0300 : Circuit := .mul c0036 c0055

def c0301 : Circuit := .add c0299 c0300

def c0302 : Circuit := .mul c0301 c0194

def c0303 : Circuit := .mul c0036 c0051

def c0304 : Circuit := .add c0298 c0303

def c0305 : Circuit := .mul c0304 c0203

def c0306 : Circuit := .mul c0036 c0049

def c0307 : Circuit := .mul c0306 c0207

def c0308 : Circuit := .add c0307 c0008

def c0309 : Circuit := .add c0305 c0308

def c0310 : Circuit := .add c0302 c0309

def c0311 : Circuit := .mul c0310 c0081

def c0312 : Circuit := .mul c0301 c0216

def c0313 : Circuit := .mul c0304 c0194

def c0314 : Circuit := .mul c0306 c0203

def c0315 : Circuit := .add c0313 c0314

def c0316 : Circuit := .add c0312 c0315

def c0317 : Circuit := .mul c0316 c0099

def c0318 : Circuit := .add c0317 c0008

def c0319 : Circuit := .add c0311 c0318

def c0320 : Circuit := .atom []

def c0321 : Circuit := .sub c0320 c0042

def c0322 : Circuit := .mul c0207 c0216

def c0323 : Circuit := .mul c0203 c0194

def c0324 : Circuit := .mul c0194 c0203

def c0325 : Circuit := .mul c0216 c0207

def c0326 : Circuit := .add c0325 c0008

def c0327 : Circuit := .add c0324 c0326

def c0328 : Circuit := .add c0323 c0327

def c0329 : Circuit := .add c0322 c0328

def c0330 : Circuit := .mul c0321 c0329

def c0331 : Circuit := .add c0319 c0330

def c0332 : Circuit := .mul c0316 c0081

def c0333 : Circuit := .mul c0304 c0216

def c0334 : Circuit := .mul c0306 c0194

def c0335 : Circuit := .add c0333 c0334

def c0336 : Circuit := .mul c0335 c0099

def c0337 : Circuit := .add c0336 c0008

def c0338 : Circuit := .add c0332 c0337

def c0339 : Circuit := .mul c0203 c0216

def c0340 : Circuit := .mul c0194 c0194

def c0341 : Circuit := .mul c0216 c0203

def c0342 : Circuit := .add c0340 c0341

def c0343 : Circuit := .add c0339 c0342

def c0344 : Circuit := .mul c0321 c0343

def c0345 : Circuit := .add c0338 c0344

def c0346 : Circuit := .mul c0335 c0081

def c0347 : Circuit := .mul c0306 c0216

def c0348 : Circuit := .mul c0347 c0099

def c0349 : Circuit := .add c0348 c0008

def c0350 : Circuit := .add c0346 c0349

def c0351 : Circuit := .mul c0194 c0216

def c0352 : Circuit := .mul c0216 c0194

def c0353 : Circuit := .add c0351 c0352

def c0354 : Circuit := .mul c0321 c0353

def c0355 : Circuit := .add c0350 c0354

def c0356 : Circuit := .mul c0347 c0081

def c0357 : Circuit := .mul c0216 c0216

def c0358 : Circuit := .mul c0321 c0357

def c0359 : Circuit := .add c0356 c0358

def c0360 : Circuit := .mul c0008 c0359

def c0361 : Circuit := .add c0355 c0360

def c0362 : Circuit := .mul c0008 c0361

def c0363 : Circuit := .add c0345 c0362

def c0364 : Circuit := .mul c0008 c0363

def c0365 : Circuit := .add c0331 c0364

def c0366 : Circuit := .mul c0002 c0359

def c0367 : Circuit := .add c0361 c0366

def c0368 : Circuit := .mul c0002 c0367

def c0369 : Circuit := .add c0363 c0368

def c0370 : Circuit := .mul c0002 c0369

def c0371 : Circuit := .add c0365 c0370

def c0372 : Circuit := .mul c0003 c0359

def c0373 : Circuit := .add c0367 c0372

def c0374 : Circuit := .mul c0003 c0373

def c0375 : Circuit := .add c0369 c0374

def c0376 : Circuit := .mul c0003 c0375

def c0377 : Circuit := .add c0371 c0376

def c0378 : Circuit := .mul c0186 c0377

def c0379 : Circuit := .add c0281 c0378

def c0380 : Circuit := .mul c0000 c0379

def c0381 : Circuit := .atom [4,-96,672,-1344]

def c0382 : Circuit := .atom [-10,272,-2352,7392,-6720]

def c0383 : Circuit := .atom [8,-272,3136,-14784,26880,-13440]

def c0384 : Circuit := .atom [-2,80,-1120,6720,-16800,13440]

def c0385 : Circuit := .mul c0002 c0384

def c0386 : Circuit := .add c0383 c0385

def c0387 : Circuit := .mul c0002 c0386

def c0388 : Circuit := .add c0382 c0387

def c0389 : Circuit := .mul c0002 c0388

def c0390 : Circuit := .add c0381 c0389

def c0391 : Circuit := .atom [25,-760,7784,-32592,53760,-26880]

def c0392 : Circuit := .atom [-20,744,-9744,55776,-141120,141120,-40320]

def c0393 : Circuit := .atom [5,-216,3360,-23520,75600,-100800,40320]

def c0394 : Circuit := .mul c0002 c0393

def c0395 : Circuit := .add c0392 c0394

def c0396 : Circuit := .mul c0002 c0395

def c0397 : Circuit := .add c0391 c0396

def c0398 : Circuit := .mul c0002 c0397

def c0399 : Circuit := .add c0382 c0398

def c0400 : Circuit := .atom [16,-704,11256,-82320,285600,-443520,262080,-40320]

def c0401 : Circuit := .atom [-4,200,-3696,31920,-134400,262080,-201600,40320]

def c0402 : Circuit := .mul c0002 c0401

def c0403 : Circuit := .add c0400 c0402

def c0404 : Circuit := .mul c0002 c0403

def c0405 : Circuit := .add c0392 c0404

def c0406 : Circuit := .mul c0002 c0405

def c0407 : Circuit := .add c0383 c0406

def c0408 : Circuit := .atom [1,-56,1176,-11760,58800,-141120,141120,-40320]

def c0409 : Circuit := .mul c0002 c0408

def c0410 : Circuit := .add c0401 c0409

def c0411 : Circuit := .mul c0002 c0410

def c0412 : Circuit := .add c0393 c0411

def c0413 : Circuit := .mul c0002 c0412

def c0414 : Circuit := .add c0384 c0413

def c0415 : Circuit := .mul c0002 c0414

def c0416 : Circuit := .add c0407 c0415

def c0417 : Circuit := .mul c0002 c0416

def c0418 : Circuit := .add c0399 c0417

def c0419 : Circuit := .mul c0002 c0418

def c0420 : Circuit := .add c0390 c0419

def c0421 : Circuit := .atom [224,-1344]

def c0422 : Circuit := .atom [-560,4704,-6720]

def c0423 : Circuit := .atom [448,-6048,20160,-13440]

def c0424 : Circuit := .atom [-112,2016,-10080,13440]

def c0425 : Circuit := .mul c0002 c0424

def c0426 : Circuit := .add c0423 c0425

def c0427 : Circuit := .mul c0002 c0426

def c0428 : Circuit := .add c0422 c0427

def c0429 : Circuit := .mul c0002 c0428

def c0430 : Circuit := .add c0421 c0429

def c0431 : Circuit := .atom [1400,-15120,40320,-26880]

def c0432 : Circuit := .atom [-1120,17808,-80640,114240,-40320]

def c0433 : Circuit := .atom [280,-5712,35280,-73920,40320]

def c0434 : Circuit := .mul c0002 c0433

def c0435 : Circuit := .add c0432 c0434

def c0436 : Circuit := .mul c0002 c0435

def c0437 : Circuit := .add c0431 c0436

def c0438 : Circuit := .mul c0002 c0437

def c0439 : Circuit := .add c0422 c0438

def c0440 : Circuit := .atom [896,-18816,122640,-288960,221760,-40320]

def c0441 : Circuit := .atom [-224,5712,-47040,147840,-161280,40320]

def c0442 : Circuit := .mul c0002 c0441

def c0443 : Circuit := .add c0440 c0442

def c0444 : Circuit := .mul c0002 c0443

def c0445 : Circuit := .add c0432 c0444

def c0446 : Circuit := .mul c0002 c0445

def c0447 : Circuit := .add c0423 c0446

def c0448 : Circuit := .atom [56,-1680,16800,-67200,100800,-40320]

def c0449 : Circuit := .mul c0002 c0448

def c0450 : Circuit := .add c0441 c0449

def c0451 : Circuit := .mul c0002 c0450

def c0452 : Circuit := .add c0433 c0451

def c0453 : Circuit := .mul c0002 c0452

def c0454 : Circuit := .add c0424 c0453

def c0455 : Circuit := .mul c0002 c0454

def c0456 : Circuit := .add c0447 c0455

def c0457 : Circuit := .mul c0002 c0456

def c0458 : Circuit := .add c0439 c0457

def c0459 : Circuit := .mul c0002 c0458

def c0460 : Circuit := .add c0430 c0459

def c0461 : Circuit := .atom [128,-672]

def c0462 : Circuit := .atom [-320,2352,-2688]

def c0463 : Circuit := .atom [256,-3024,8064,-3360]

def c0464 : Circuit := .atom [-64,1008,-4032,3360]

def c0465 : Circuit := .mul c0002 c0464

def c0466 : Circuit := .add c0463 c0465

def c0467 : Circuit := .mul c0002 c0466

def c0468 : Circuit := .add c0462 c0467

def c0469 : Circuit := .mul c0002 c0468

def c0470 : Circuit := .add c0461 c0469

def c0471 : Circuit := .atom [-320,2576,-4032]

def c0472 : Circuit := .atom [800,-8120,20832,-13440]

def c0473 : Circuit := .atom [-640,9352,-38304,48720,-13440]

def c0474 : Circuit := .atom [160,-2968,16128,-28560,13440]

def c0475 : Circuit := .mul c0002 c0474

def c0476 : Circuit := .add c0473 c0475

def c0477 : Circuit := .mul c0002 c0476

def c0478 : Circuit := .add c0472 c0477

def c0479 : Circuit := .mul c0002 c0478

def c0480 : Circuit := .add c0471 c0479

def c0481 : Circuit := .atom [256,-3584,12768,-10080]

def c0482 : Circuit := .atom [-640,10304,-47376,68880,-26880]

def c0483 : Circuit := .atom [512,-10528,66864,-152880,114240,-20160]

def c0484 : Circuit := .atom [-128,3136,-24528,72240,-73920,20160]

def c0485 : Circuit := .mul c0002 c0484

def c0486 : Circuit := .add c0483 c0485

def c0487 : Circuit := .mul c0002 c0486

def c0488 : Circuit := .add c0482 c0487

def c0489 : Circuit := .mul c0002 c0488

def c0490 : Circuit := .add c0481 c0489

def c0491 : Circuit := .atom [-64,1232,-6720,10080]

def c0492 : Circuit := .atom [160,-3416,22176,-48720,26880]

def c0493 : Circuit := .atom [-128,3304,-27552,87360,-94080,20160]

def c0494 : Circuit := .atom [32,-952,9408,-36960,53760,-20160]

def c0495 : Circuit := .mul c0002 c0494

def c0496 : Circuit := .add c0493 c0495

def c0497 : Circuit := .mul c0002 c0496

def c0498 : Circuit := .add c0492 c0497

def c0499 : Circuit := .mul c0002 c0498

def c0500 : Circuit := .add c0491 c0499

def c0501 : Circuit := .mul c0002 c0500

def c0502 : Circuit := .add c0490 c0501

def c0503 : Circuit := .mul c0002 c0502

def c0504 : Circuit := .add c0480 c0503

def c0505 : Circuit := .mul c0002 c0504

def c0506 : Circuit := .add c0470 c0505

def c0507 : Circuit := .sub c0460 c0506

def c0508 : Circuit := .mul c0420 c0507

def c0509 : Circuit := .atom [32,-448,1344]

def c0510 : Circuit := .atom [-80,1344,-6048,6720]

def c0511 : Circuit := .atom [64,-1456,10080,-23520,13440]

def c0512 : Circuit := .atom [-16,448,-4032,13440,-13440]

def c0513 : Circuit := .mul c0002 c0512

def c0514 : Circuit := .add c0511 c0513

def c0515 : Circuit := .mul c0002 c0514

def c0516 : Circuit := .add c0510 c0515

def c0517 : Circuit := .mul c0002 c0516

def c0518 : Circuit := .add c0509 c0517

def c0519 : Circuit := .atom [200,-3920,23184,-47040,26880]

def c0520 : Circuit := .atom [-160,4088,-33936,109200,-127680,40320]

def c0521 : Circuit := .atom [40,-1232,12768,-53760,87360,-40320]

def c0522 : Circuit := .mul c0002 c0521

def c0523 : Circuit := .add c0520 c0522

def c0524 : Circuit := .mul c0002 c0523

def c0525 : Circuit := .add c0519 c0524

def c0526 : Circuit := .mul c0002 c0525

def c0527 : Circuit := .add c0510 c0526

def c0528 : Circuit := .atom [128,-4032,43344,-194880,362880,-241920,40320]

def c0529 : Circuit := .atom [-32,1176,-15120,84000,-201600,181440,-40320]

def c0530 : Circuit := .mul c0002 c0529

def c0531 : Circuit := .add c0528 c0530

def c0532 : Circuit := .mul c0002 c0531

def c0533 : Circuit := .add c0520 c0532

def c0534 : Circuit := .mul c0002 c0533

def c0535 : Circuit := .add c0511 c0534

def c0536 : Circuit := .atom [8,-336,5040,-33600,100800,-120960,40320]

def c0537 : Circuit := .mul c0002 c0536

def c0538 : Circuit := .add c0529 c0537

def c0539 : Circuit := .mul c0002 c0538

def c0540 : Circuit := .add c0521 c0539

def c0541 : Circuit := .mul c0002 c0540

def c0542 : Circuit := .add c0512 c0541

def c0543 : Circuit := .mul c0002 c0542

def c0544 : Circuit := .add c0535 c0543

def c0545 : Circuit := .mul c0002 c0544

def c0546 : Circuit := .add c0527 c0545

def c0547 : Circuit := .mul c0002 c0546

def c0548 : Circuit := .add c0518 c0547

def c0549 : Circuit := .atom [20,-256,672]

def c0550 : Circuit := .atom [-50,768,-3024,2688]

def c0551 : Circuit := .atom [40,-832,5040,-9408,3360]

def c0552 : Circuit := .atom [-10,256,-2016,5376,-3360]

def c0553 : Circuit := .mul c0002 c0552

def c0554 : Circuit := .add c0551 c0553

def c0555 : Circuit := .mul c0002 c0554

def c0556 : Circuit := .add c0550 c0555

def c0557 : Circuit := .mul c0002 c0556

def c0558 : Circuit := .add c0549 c0557

def c0559 : Circuit := .atom [-50,800,-3472,4032]

def c0560 : Circuit := .atom [125,-2320,12936,-24864,13440]

def c0561 : Circuit := .atom [-100,2400,-18424,53760,-55440,13440]

def c0562 : Circuit := .atom [25,-720,6832,-25536,35280,-13440]

def c0563 : Circuit := .mul c0002 c0562

def c0564 : Circuit := .add c0561 c0563

def c0565 : Circuit := .mul c0002 c0564

def c0566 : Circuit := .add c0560 c0565

def c0567 : Circuit := .mul c0002 c0566

def c0568 : Circuit := .add c0559 c0567

def c0569 : Circuit := .atom [40,-912,6384,-15456,10080]

def c0570 : Circuit := .atom [-100,2536,-20888,66864,-78960,26880]

def c0571 : Circuit := .atom [80,-2464,25760,-111888,199920,-127680,20160]

def c0572 : Circuit := .atom [-20,712,-8792,46368,-104160,87360,-20160]

def c0573 : Circuit := .mul c0002 c0572

def c0574 : Circuit := .add c0571 c0573

def c0575 : Circuit := .mul c0002 c0574

def c0576 : Circuit := .add c0570 c0575

def c0577 : Circuit := .mul c0002 c0576

def c0578 : Circuit := .add c0569 c0577

def c0579 : Circuit := .atom [-10,288,-2688,9408,-10080]

def c0580 : Circuit := .atom [25,-784,8288,-35616,58800,-26880]

def c0581 : Circuit := .atom [-20,736,-9464,52416,-124320,107520,-20160]

def c0582 : Circuit := .atom [5,-208,3080,-20160,58800,-67200,20160]

def c0583 : Circuit := .mul c0002 c0582

def c0584 : Circuit := .add c0581 c0583

def c0585 : Circuit := .mul c0002 c0584

def c0586 : Circuit := .add c0580 c0585

def c0587 : Circuit := .mul c0002 c0586

def c0588 : Circuit := .add c0579 c0587

def c0589 : Circuit := .mul c0002 c0588

def c0590 : Circuit := .add c0578 c0589

def c0591 : Circuit := .mul c0002 c0590

def c0592 : Circuit := .add c0568 c0591

def c0593 : Circuit := .mul c0002 c0592

def c0594 : Circuit := .add c0558 c0593

def c0595 : Circuit := .sub c0548 c0594

def c0596 : Circuit := .mul c0548 c0595

def c0597 : Circuit := .sub c0508 c0596

def c0598 : Circuit := .sub c0320 c0597

def c0599 : Circuit := .mul c0548 c0460

def c0600 : Circuit := .atom [1344]

def c0601 : Circuit := .atom [-3360,6720]

def c0602 : Circuit := .atom [2688,-16800,13440]

def c0603 : Circuit := .atom [-672,6720,-13440]

def c0604 : Circuit := .mul c0002 c0603

def c0605 : Circuit := .add c0602 c0604

def c0606 : Circuit := .mul c0002 c0605

def c0607 : Circuit := .add c0601 c0606

def c0608 : Circuit := .mul c0002 c0607

def c0609 : Circuit := .add c0600 c0608

def c0610 : Circuit := .atom [8400,-33600,26880]

def c0611 : Circuit := .atom [-6720,55440,-100800,40320]

def c0612 : Circuit := .atom [1680,-20160,60480,-40320]

def c0613 : Circuit := .mul c0002 c0612

def c0614 : Circuit := .add c0611 c0613

def c0615 : Circuit := .mul c0002 c0614

def c0616 : Circuit := .add c0610 c0615

def c0617 : Circuit := .mul c0002 c0616

def c0618 : Circuit := .add c0601 c0617

def c0619 : Circuit := .atom [5376,-67200,221760,-201600,40320]

def c0620 : Circuit := .atom [-1344,21840,-100800,141120,-40320]

def c0621 : Circuit := .mul c0002 c0620

def c0622 : Circuit := .add c0619 c0621

def c0623 : Circuit := .mul c0002 c0622

def c0624 : Circuit := .add c0611 c0623

def c0625 : Circuit := .mul c0002 c0624

def c0626 : Circuit := .add c0602 c0625

def c0627 : Circuit := .atom [336,-6720,40320,-80640,40320]

def c0628 : Circuit := .mul c0002 c0627

def c0629 : Circuit := .add c0620 c0628

def c0630 : Circuit := .mul c0002 c0629

def c0631 : Circuit := .add c0612 c0630

def c0632 : Circuit := .mul c0002 c0631

def c0633 : Circuit := .add c0603 c0632

def c0634 : Circuit := .mul c0002 c0633

def c0635 : Circuit := .add c0626 c0634

def c0636 : Circuit := .mul c0002 c0635

def c0637 : Circuit := .add c0618 c0636

def c0638 : Circuit := .mul c0002 c0637

def c0639 : Circuit := .add c0609 c0638

def c0640 : Circuit := .mul c0420 c0639

def c0641 : Circuit := .add c0599 c0640

def c0642 : Circuit := .mul c0460 c0548

def c0643 : Circuit := .sub c0641 c0642

def c0644 : Circuit := .sub c0643 c0599

def c0645 : Circuit := .mul c0598 c0644

def c0646 : Circuit := .mul c0548 c0507

def c0647 : Circuit := .atom [672]

def c0648 : Circuit := .atom [-1680,2688]

def c0649 : Circuit := .atom [1344,-6720,3360]

def c0650 : Circuit := .atom [-336,2688,-3360]

def c0651 : Circuit := .mul c0002 c0650

def c0652 : Circuit := .add c0649 c0651

def c0653 : Circuit := .mul c0002 c0652

def c0654 : Circuit := .add c0648 c0653

def c0655 : Circuit := .mul c0002 c0654

def c0656 : Circuit := .add c0647 c0655

def c0657 : Circuit := .atom [-1680,4032]

def c0658 : Circuit := .atom [4200,-16800,13440]

def c0659 : Circuit := .atom [-3360,24864,-42000,13440]

def c0660 : Circuit := .atom [840,-8736,21840,-13440]

def c0661 : Circuit := .mul c0002 c0660

def c0662 : Circuit := .add c0659 c0661

def c0663 : Circuit := .mul c0002 c0662

def c0664 : Circuit := .add c0658 c0663

def c0665 : Circuit := .mul c0002 c0664

def c0666 : Circuit := .add c0657 c0665

def c0667 : Circuit := .atom [1344,-10080,10080]

def c0668 : Circuit := .atom [-3360,30576,-58800,26880]

def c0669 : Circuit := .atom [2688,-33600,110880,-100800,20160]

def c0670 : Circuit := .atom [-672,10416,-45360,60480,-20160]

def c0671 : Circuit := .mul c0002 c0670

def c0672 : Circuit := .add c0669 c0671

def c0673 : Circuit := .mul c0002 c0672

def c0674 : Circuit := .add c0668 c0673

def c0675 : Circuit := .mul c0002 c0674

def c0676 : Circuit := .add c0667 c0675

def c0677 : Circuit := .atom [-336,4032,-10080]

def c0678 : Circuit := .atom [840,-11424,38640,-26880]

def c0679 : Circuit := .atom [-672,11424,-55440,80640,-20160]

def c0680 : Circuit := .atom [168,-3360,20160,-40320,20160]

def c0681 : Circuit := .mul c0002 c0680

def c0682 : Circuit := .add c0679 c0681

def c0683 : Circuit := .mul c0002 c0682

def c0684 : Circuit := .add c0678 c0683

def c0685 : Circuit := .mul c0002 c0684

def c0686 : Circuit := .add c0677 c0685

def c0687 : Circuit := .mul c0002 c0686

def c0688 : Circuit := .add c0676 c0687

def c0689 : Circuit := .mul c0002 c0688

def c0690 : Circuit := .add c0666 c0689

def c0691 : Circuit := .mul c0002 c0690

def c0692 : Circuit := .add c0656 c0691

def c0693 : Circuit := .sub c0639 c0692

def c0694 : Circuit := .mul c0420 c0693

def c0695 : Circuit := .add c0646 c0694

def c0696 : Circuit := .mul c0460 c0595

def c0697 : Circuit := .sub c0695 c0696

def c0698 : Circuit := .sub c0697 c0646

def c0699 : Circuit := .sub c0320 c0698

def c0700 : Circuit := .mul c0420 c0460

def c0701 : Circuit := .mul c0548 c0548

def c0702 : Circuit := .sub c0700 c0701

def c0703 : Circuit := .mul c0699 c0702

def c0704 : Circuit := .sub c0645 c0703

def c0705 : Circuit := .mul c0049 c0704

def c0706 : Circuit := .mul c0001 c0705

def c0707 : Circuit := .mul c0706 c0705

def c0708 : Circuit := .mul c0707 c0705

def c0709 : Circuit := .mul c0380 c0708

def c0710 : Circuit := .mul c0036 c0278

def c0711 : Circuit := .mul c0186 c0375

def c0712 : Circuit := .add c0710 c0711

def c0713 : Circuit := .mul c0118 c0037

def c0714 : Circuit := .atom [96,-672]

def c0715 : Circuit := .atom [-240,2128,-2688]

def c0716 : Circuit := .atom [192,-2464,7392,-3360]

def c0717 : Circuit := .atom [-48,784,-3360,3360]

def c0718 : Circuit := .mul c0002 c0717

def c0719 : Circuit := .add c0716 c0718

def c0720 : Circuit := .mul c0002 c0719

def c0721 : Circuit := .add c0715 c0720

def c0722 : Circuit := .mul c0002 c0721

def c0723 : Circuit := .add c0714 c0722

def c0724 : Circuit := .atom [-240,2352,-4032]

def c0725 : Circuit := .atom [600,-7000,19488,-13440]

def c0726 : Circuit := .atom [-480,7504,-33264,45360,-13440]

def c0727 : Circuit := .atom [120,-2296,13104,-25200,13440]

def c0728 : Circuit := .mul c0002 c0727

def c0729 : Circuit := .add c0726 c0728

def c0730 : Circuit := .mul c0002 c0729

def c0731 : Circuit := .add c0725 c0730

def c0732 : Circuit := .mul c0002 c0731

def c0733 : Circuit := .add c0724 c0732

def c0734 : Circuit := .atom [192,-3024,12096,-10080]

def c0735 : Circuit := .atom [-480,8456,-42336,65520,-26880]

def c0736 : Circuit := .atom [384,-8288,55776,-136080,107520,-20160]

def c0737 : Circuit := .atom [-96,2408,-19488,60480,-67200,20160]

def c0738 : Circuit := .mul c0002 c0737

def c0739 : Circuit := .add c0736 c0738

def c0740 : Circuit := .mul c0002 c0739

def c0741 : Circuit := .add c0735 c0740

def c0742 : Circuit := .mul c0002 c0741

def c0743 : Circuit := .add c0734 c0742

def c0744 : Circuit := .atom [-48,1008,-6048,10080]

def c0745 : Circuit := .atom [120,-2744,19152,-45360,26880]

def c0746 : Circuit := .atom [-96,2576,-22512,75600,-87360,20160]

def c0747 : Circuit := .atom [24,-728,7392,-30240,47040,-20160]

def c0748 : Circuit := .mul c0002 c0747

def c0749 : Circuit := .add c0746 c0748

def c0750 : Circuit := .mul c0002 c0749

def c0751 : Circuit := .add c0745 c0750

def c0752 : Circuit := .mul c0002 c0751

def c0753 : Circuit := .add c0744 c0752

def c0754 : Circuit := .mul c0002 c0753

def c0755 : Circuit := .add c0743 c0754

def c0756 : Circuit := .mul c0002 c0755

def c0757 : Circuit := .add c0733 c0756

def c0758 : Circuit := .mul c0002 c0757

def c0759 : Circuit := .add c0723 c0758

def c0760 : Circuit := .mul c0548 c0759

def c0761 : Circuit := .mul c0420 c0692

def c0762 : Circuit := .add c0760 c0761

def c0763 : Circuit := .mul c0759 c0548

def c0764 : Circuit := .sub c0762 c0763

def c0765 : Circuit := .atom [12,-192,672]

def c0766 : Circuit := .atom [-30,544,-2576,2688]

def c0767 : Circuit := .atom [24,-544,3696,-8064,3360]

def c0768 : Circuit := .atom [-6,160,-1344,4032,-3360]

def c0769 : Circuit := .mul c0002 c0768

def c0770 : Circuit := .add c0767 c0769

def c0771 : Circuit := .mul c0002 c0770

def c0772 : Circuit := .add c0766 c0771

def c0773 : Circuit := .mul c0002 c0772

def c0774 : Circuit := .add c0765 c0773

def c0775 : Circuit := .atom [-30,576,-3024,4032]

def c0776 : Circuit := .atom [75,-1600,10248,-22176,13440]

def c0777 : Circuit := .atom [-60,1552,-13048,42336,-48720,13440]

def c0778 : Circuit := .atom [15,-448,4480,-18144,28560,-13440]

def c0779 : Circuit := .mul c0002 c0778

def c0780 : Circuit := .add c0777 c0779

def c0781 : Circuit := .mul c0002 c0780

def c0782 : Circuit := .add c0776 c0781

def c0783 : Circuit := .mul c0002 c0782

def c0784 : Circuit := .add c0775 c0783

def c0785 : Circuit := .atom [24,-624,5040,-14112,10080]

def c0786 : Circuit := .atom [-60,1688,-15512,55440,-72240,26880]

def c0787 : Circuit := .atom [48,-1568,17584,-82992,162960,-114240,20160]

def c0788 : Circuit := .atom [-12,440,-5656,31584,-77280,73920,-20160]

def c0789 : Circuit := .mul c0002 c0788

def c0790 : Circuit := .add c0787 c0789

def c0791 : Circuit := .mul c0002 c0790

def c0792 : Circuit := .add c0786 c0791

def c0793 : Circuit := .mul c0002 c0792

def c0794 : Circuit := .add c0785 c0793

def c0795 : Circuit := .atom [-6,192,-2016,8064,-10080]

def c0796 : Circuit := .atom [15,-512,5936,-28224,52080,-26880]

def c0797 : Circuit := .atom [-12,464,-6328,37632,-97440,94080,-20160]

def c0798 : Circuit := .atom [3,-128,1960,-13440,42000,-53760,20160]

def c0799 : Circuit := .mul c0002 c0798

def c0800 : Circuit := .add c0797 c0799

def c0801 : Circuit := .mul c0002 c0800

def c0802 : Circuit := .add c0796 c0801

def c0803 : Circuit := .mul c0002 c0802

def c0804 : Circuit := .add c0795 c0803

def c0805 : Circuit := .mul c0002 c0804

def c0806 : Circuit := .add c0794 c0805

def c0807 : Circuit := .mul c0002 c0806

def c0808 : Circuit := .add c0784 c0807

def c0809 : Circuit := .mul c0002 c0808

def c0810 : Circuit := .add c0774 c0809

def c0811 : Circuit := .mul c0810 c0460

def c0812 : Circuit := .sub c0764 c0811

def c0813 : Circuit := .sub c0320 c0812

def c0814 : Circuit := .mul c0598 c0813

def c0815 : Circuit := .atom [60,-384]

def c0816 : Circuit := .atom [-150,1216,-1344]

def c0817 : Circuit := .atom [120,-1408,3696,-1344]

def c0818 : Circuit := .atom [-30,448,-1680,1344]

def c0819 : Circuit := .mul c0002 c0818

def c0820 : Circuit := .add c0817 c0819

def c0821 : Circuit := .mul c0002 c0820

def c0822 : Circuit := .add c0816 c0821

def c0823 : Circuit := .mul c0002 c0822

def c0824 : Circuit := .add c0815 c0823

def c0825 : Circuit := .atom [-150,1440,-2688]

def c0826 : Circuit := .atom [375,-4240,11872,-8064]

def c0827 : Circuit := .atom [-300,4480,-19096,25536,-6720]

def c0828 : Circuit := .atom [75,-1360,7336,-13440,6720]

def c0829 : Circuit := .mul c0002 c0828

def c0830 : Circuit := .add c0827 c0829

def c0831 : Circuit := .mul c0002 c0830

def c0832 : Circuit := .add c0826 c0831

def c0833 : Circuit := .mul c0002 c0832

def c0834 : Circuit := .add c0825 c0833

def c0835 : Circuit := .atom [120,-1968,8400,-8064]

def c0836 : Circuit := .atom [-300,5432,-28168,45696,-20160]

def c0837 : Circuit := .atom [240,-5216,35392,-87696,72240,-13440]

def c0838 : Circuit := .atom [-60,1496,-12040,37296,-42000,13440]

def c0839 : Circuit := .mul c0002 c0838

def c0840 : Circuit := .add c0837 c0839

def c0841 : Circuit := .mul c0002 c0840

def c0842 : Circuit := .add c0836 c0841

def c0843 : Circuit := .mul c0002 c0842

def c0844 : Circuit := .add c0835 c0843

def c0845 : Circuit := .atom [-30,672,-4368,8064]

def c0846 : Circuit := .atom [75,-1808,13384,-33600,20160]

def c0847 : Circuit := .atom [-60,1664,-15064,52416,-62160,13440]

def c0848 : Circuit := .atom [15,-464,4816,-20160,31920,-13440]

def c0849 : Circuit := .mul c0002 c0848

def c0850 : Circuit := .add c0847 c0849

def c0851 : Circuit := .mul c0002 c0850

def c0852 : Circuit := .add c0846 c0851

def c0853 : Circuit := .mul c0002 c0852

def c0854 : Circuit := .add c0845 c0853

def c0855 : Circuit := .mul c0002 c0854

def c0856 : Circuit := .add c0844 c0855

def c0857 : Circuit := .mul c0002 c0856

def c0858 : Circuit := .add c0834 c0857

def c0859 : Circuit := .mul c0002 c0858

def c0860 : Circuit := .add c0824 c0859

def c0861 : Circuit := .sub c0759 c0860

def c0862 : Circuit := .mul c0420 c0861

def c0863 : Circuit := .mul c0810 c0595

def c0864 : Circuit := .sub c0862 c0863

def c0865 : Circuit := .mul c0864 c0644

def c0866 : Circuit := .add c0814 c0865

def c0867 : Circuit := .mul c0420 c0759

def c0868 : Circuit := .mul c0810 c0548

def c0869 : Circuit := .sub c0867 c0868

def c0870 : Circuit := .sub c0320 c0869

def c0871 : Circuit := .mul c0699 c0870

def c0872 : Circuit := .sub c0866 c0871

def c0873 : Circuit := .mul c0548 c0861

def c0874 : Circuit := .atom [384]

def c0875 : Circuit := .atom [-960,1344]

def c0876 : Circuit := .atom [768,-3360,1344]

def c0877 : Circuit := .atom [-192,1344,-1344]

def c0878 : Circuit := .mul c0002 c0877

def c0879 : Circuit := .add c0876 c0878

def c0880 : Circuit := .mul c0002 c0879

def c0881 : Circuit := .add c0875 c0880

def c0882 : Circuit := .mul c0002 c0881

def c0883 : Circuit := .add c0874 c0882

def c0884 : Circuit := .atom [-960,2688]

def c0885 : Circuit := .atom [2400,-10080,8064]

def c0886 : Circuit := .atom [-1920,13776,-23520,6720]

def c0887 : Circuit := .atom [480,-4704,11424,-6720]

def c0888 : Circuit := .mul c0002 c0887

def c0889 : Circuit := .add c0886 c0888

def c0890 : Circuit := .mul c0002 c0889

def c0891 : Circuit := .add c0885 c0890

def c0892 : Circuit := .mul c0002 c0891

def c0893 : Circuit := .add c0884 c0892

def c0894 : Circuit := .atom [768,-6720,8064]

def c0895 : Circuit := .atom [-1920,19488,-40320,20160]

def c0896 : Circuit := .atom [1536,-20160,69216,-67200,13440]

def c0897 : Circuit := .atom [-384,6048,-26880,36960,-13440]

def c0898 : Circuit := .mul c0002 c0897

def c0899 : Circuit := .add c0896 c0898

def c0900 : Circuit := .mul c0002 c0899

def c0901 : Circuit := .add c0895 c0900

def c0902 : Circuit := .mul c0002 c0901

def c0903 : Circuit := .add c0894 c0902

def c0904 : Circuit := .atom [-192,2688,-8064]

def c0905 : Circuit := .atom [480,-7392,28224,-20160]

def c0906 : Circuit := .atom [-384,7056,-36960,57120,-13440]

def c0907 : Circuit := .atom [96,-2016,12768,-26880,13440]

def c0908 : Circuit := .mul c0002 c0907

def c0909 : Circuit := .add c0906 c0908

def c0910 : Circuit := .mul c0002 c0909

def c0911 : Circuit := .add c0905 c0910

def c0912 : Circuit := .mul c0002 c0911

def c0913 : Circuit := .add c0904 c0912

def c0914 : Circuit := .mul c0002 c0913

def c0915 : Circuit := .add c0903 c0914

def c0916 : Circuit := .mul c0002 c0915

def c0917 : Circuit := .add c0893 c0916

def c0918 : Circuit := .mul c0002 c0917

def c0919 : Circuit := .add c0883 c0918

def c0920 : Circuit := .sub c0692 c0919

def c0921 : Circuit := .mul c0420 c0920

def c0922 : Circuit := .add c0873 c0921

def c0923 : Circuit := .mul c0759 c0595

def c0924 : Circuit := .sub c0922 c0923

def c0925 : Circuit := .mul c0810 c0507

def c0926 : Circuit := .sub c0924 c0925

def c0927 : Circuit := .mul c0926 c0702

def c0928 : Circuit := .sub c0872 c0927

def c0929 : Circuit := .mul c0713 c0928

def c0930 : Circuit := .mul c0000 c0705

def c0931 : Circuit := .sub c0929 c0930

def c0932 : Circuit := .mul c0712 c0931

def c0933 : Circuit := .mul c0932 c0707

def c0934 : Circuit := .add c0709 c0933

def c0935 : Circuit := .mul c0036 c0276

def c0936 : Circuit := .mul c0186 c0373

def c0937 : Circuit := .add c0935 c0936

def c0938 : Circuit := .mul c0001 c0931

def c0939 : Circuit := .mul c0938 c0931

def c0940 : Circuit := .mul c0864 c0813

def c0941 : Circuit := .mul c0926 c0870

def c0942 : Circuit := .sub c0940 c0941

def c0943 : Circuit := .sub c0942 c0929

def c0944 : Circuit := .add c0943 c0705

def c0945 : Circuit := .mul c0000 c0944

def c0946 : Circuit := .mul c0945 c0705

def c0947 : Circuit := .sub c0939 c0946

def c0948 : Circuit := .mul c0937 c0947

def c0949 : Circuit := .mul c0948 c0705

def c0950 : Circuit := .add c0934 c0949

def c0951 : Circuit := .mul c0036 c0262

def c0952 : Circuit := .mul c0186 c0359

def c0953 : Circuit := .add c0951 c0952

def c0954 : Circuit := .mul c0939 c0931

def c0955 : Circuit := .mul c0016 c0931

def c0956 : Circuit := .mul c0955 c0944

def c0957 : Circuit := .mul c0956 c0705

def c0958 : Circuit := .sub c0954 c0957

def c0959 : Circuit := .mul c0953 c0958

def c0960 : Circuit := .add c0950 c0959

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.Dag
