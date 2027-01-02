import OMAReductions.R_oeis_a219052_R1_H2_R1_H2_R1

/-!
For every n with 1234 < n ≤ 2468 an explicit prime q ≤ n/2 is chosen with
p = n - q * c n prime and p^2 + q^2 - 1 prime; each finite case is checked
by direct arithmetic and primality evaluation.
-/

namespace Aux

private theorem exists_1235 : ∃ p q : ℕ, 1235 = p + q * OMA.S_oeis_a219052.c 1235 ∧ 2 * q ≤ 1235 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨229, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ p q : ℕ, 1236 = p + q * OMA.S_oeis_a219052.c 1236 ∧ 2 * q ≤ 1236 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨643, 593, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ p q : ℕ, 1237 = p + q * OMA.S_oeis_a219052.c 1237 ∧ 2 * q ≤ 1237 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ p q : ℕ, 1238 = p + q * OMA.S_oeis_a219052.c 1238 ∧ 2 * q ≤ 1238 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨619, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ p q : ℕ, 1239 = p + q * OMA.S_oeis_a219052.c 1239 ∧ 2 * q ≤ 1239 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨257, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ p q : ℕ, 1240 = p + q * OMA.S_oeis_a219052.c 1240 ∧ 2 * q ≤ 1240 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨809, 431, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ p q : ℕ, 1241 = p + q * OMA.S_oeis_a219052.c 1241 ∧ 2 * q ≤ 1241 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨223, 509, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ p q : ℕ, 1242 = p + q * OMA.S_oeis_a219052.c 1242 ∧ 2 * q ≤ 1242 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨641, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ p q : ℕ, 1243 = p + q * OMA.S_oeis_a219052.c 1243 ∧ 2 * q ≤ 1243 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨89, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ p q : ℕ, 1244 = p + q * OMA.S_oeis_a219052.c 1244 ∧ 2 * q ≤ 1244 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨811, 433, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ p q : ℕ, 1245 = p + q * OMA.S_oeis_a219052.c 1245 ∧ 2 * q ≤ 1245 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ p q : ℕ, 1246 = p + q * OMA.S_oeis_a219052.c 1246 ∧ 2 * q ≤ 1246 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨857, 389, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ p q : ℕ, 1247 = p + q * OMA.S_oeis_a219052.c 1247 ∧ 2 * q ≤ 1247 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨109, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ p q : ℕ, 1248 = p + q * OMA.S_oeis_a219052.c 1248 ∧ 2 * q ≤ 1248 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨641, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ p q : ℕ, 1249 = p + q * OMA.S_oeis_a219052.c 1249 ∧ 2 * q ≤ 1249 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨383, 433, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ p q : ℕ, 1250 = p + q * OMA.S_oeis_a219052.c 1250 ∧ 2 * q ≤ 1250 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨631, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ p q : ℕ, 1251 = p + q * OMA.S_oeis_a219052.c 1251 ∧ 2 * q ≤ 1251 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 487, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ p q : ℕ, 1252 = p + q * OMA.S_oeis_a219052.c 1252 ∧ 2 * q ≤ 1252 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨761, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ p q : ℕ, 1253 = p + q * OMA.S_oeis_a219052.c 1253 ∧ 2 * q ≤ 1253 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨211, 521, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ p q : ℕ, 1254 = p + q * OMA.S_oeis_a219052.c 1254 ∧ 2 * q ≤ 1254 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨647, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ p q : ℕ, 1255 = p + q * OMA.S_oeis_a219052.c 1255 ∧ 2 * q ≤ 1255 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨29, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ p q : ℕ, 1256 = p + q * OMA.S_oeis_a219052.c 1256 ∧ 2 * q ≤ 1256 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨757, 499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ p q : ℕ, 1257 = p + q * OMA.S_oeis_a219052.c 1257 ∧ 2 * q ≤ 1257 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 509, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ p q : ℕ, 1258 = p + q * OMA.S_oeis_a219052.c 1258 ∧ 2 * q ≤ 1258 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨641, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ p q : ℕ, 1259 = p + q * OMA.S_oeis_a219052.c 1259 ∧ 2 * q ≤ 1259 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨73, 593, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ p q : ℕ, 1260 = p + q * OMA.S_oeis_a219052.c 1260 ∧ 2 * q ≤ 1260 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨641, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ p q : ℕ, 1261 = p + q * OMA.S_oeis_a219052.c 1261 ∧ 2 * q ≤ 1261 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 457, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ p q : ℕ, 1262 = p + q * OMA.S_oeis_a219052.c 1262 ∧ 2 * q ≤ 1262 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨661, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ p q : ℕ, 1263 = p + q * OMA.S_oeis_a219052.c 1263 ∧ 2 * q ≤ 1263 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨257, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ p q : ℕ, 1264 = p + q * OMA.S_oeis_a219052.c 1264 ∧ 2 * q ≤ 1264 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨701, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ p q : ℕ, 1265 = p + q * OMA.S_oeis_a219052.c 1265 ∧ 2 * q ≤ 1265 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨283, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ p q : ℕ, 1266 = p + q * OMA.S_oeis_a219052.c 1266 ∧ 2 * q ≤ 1266 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨653, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ p q : ℕ, 1267 = p + q * OMA.S_oeis_a219052.c 1267 ∧ 2 * q ≤ 1267 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨353, 457, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ p q : ℕ, 1268 = p + q * OMA.S_oeis_a219052.c 1268 ∧ 2 * q ≤ 1268 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨661, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ p q : ℕ, 1269 = p + q * OMA.S_oeis_a219052.c 1269 ∧ 2 * q ≤ 1269 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨227, 521, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ p q : ℕ, 1270 = p + q * OMA.S_oeis_a219052.c 1270 ∧ 2 * q ≤ 1270 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨653, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ p q : ℕ, 1271 = p + q * OMA.S_oeis_a219052.c 1271 ∧ 2 * q ≤ 1271 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 479, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ p q : ℕ, 1272 = p + q * OMA.S_oeis_a219052.c 1272 ∧ 2 * q ≤ 1272 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨641, 631, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ p q : ℕ, 1273 = p + q * OMA.S_oeis_a219052.c 1273 ∧ 2 * q ≤ 1273 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨179, 547, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ p q : ℕ, 1274 = p + q * OMA.S_oeis_a219052.c 1274 ∧ 2 * q ≤ 1274 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨661, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ p q : ℕ, 1275 = p + q * OMA.S_oeis_a219052.c 1275 ∧ 2 * q ≤ 1275 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ p q : ℕ, 1276 = p + q * OMA.S_oeis_a219052.c 1276 ∧ 2 * q ≤ 1276 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨773, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ p q : ℕ, 1277 = p + q * OMA.S_oeis_a219052.c 1277 ∧ 2 * q ≤ 1277 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨271, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ p q : ℕ, 1278 = p + q * OMA.S_oeis_a219052.c 1278 ∧ 2 * q ≤ 1278 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨647, 631, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ p q : ℕ, 1279 = p + q * OMA.S_oeis_a219052.c 1279 ∧ 2 * q ≤ 1279 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨197, 541, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ p q : ℕ, 1280 = p + q * OMA.S_oeis_a219052.c 1280 ∧ 2 * q ≤ 1280 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨673, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ p q : ℕ, 1281 = p + q * OMA.S_oeis_a219052.c 1281 ∧ 2 * q ≤ 1281 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 509, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ p q : ℕ, 1282 = p + q * OMA.S_oeis_a219052.c 1282 ∧ 2 * q ≤ 1282 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨839, 443, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ p q : ℕ, 1283 = p + q * OMA.S_oeis_a219052.c 1283 ∧ 2 * q ≤ 1283 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨157, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ p q : ℕ, 1284 = p + q * OMA.S_oeis_a219052.c 1284 ∧ 2 * q ≤ 1284 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨727, 557, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ p q : ℕ, 1285 = p + q * OMA.S_oeis_a219052.c 1285 ∧ 2 * q ≤ 1285 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨191, 547, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ p q : ℕ, 1286 = p + q * OMA.S_oeis_a219052.c 1286 ∧ 2 * q ≤ 1286 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨673, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ p q : ℕ, 1287 = p + q * OMA.S_oeis_a219052.c 1287 ∧ 2 * q ≤ 1287 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨241, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ p q : ℕ, 1288 = p + q * OMA.S_oeis_a219052.c 1288 ∧ 2 * q ≤ 1288 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨809, 479, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ p q : ℕ, 1289 = p + q * OMA.S_oeis_a219052.c 1289 ∧ 2 * q ≤ 1289 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨283, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ p q : ℕ, 1290 = p + q * OMA.S_oeis_a219052.c 1290 ∧ 2 * q ≤ 1290 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨673, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ p q : ℕ, 1291 = p + q * OMA.S_oeis_a219052.c 1291 ∧ 2 * q ≤ 1291 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨197, 547, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ p q : ℕ, 1292 = p + q * OMA.S_oeis_a219052.c 1292 ∧ 2 * q ≤ 1292 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨859, 433, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ p q : ℕ, 1293 = p + q * OMA.S_oeis_a219052.c 1293 ∧ 2 * q ≤ 1293 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨211, 541, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ p q : ℕ, 1294 = p + q * OMA.S_oeis_a219052.c 1294 ∧ 2 * q ≤ 1294 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨827, 467, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ p q : ℕ, 1295 = p + q * OMA.S_oeis_a219052.c 1295 ∧ 2 * q ≤ 1295 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 509, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ p q : ℕ, 1296 = p + q * OMA.S_oeis_a219052.c 1296 ∧ 2 * q ≤ 1296 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨727, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ p q : ℕ, 1297 = p + q * OMA.S_oeis_a219052.c 1297 ∧ 2 * q ≤ 1297 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨251, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ p q : ℕ, 1298 = p + q * OMA.S_oeis_a219052.c 1298 ∧ 2 * q ≤ 1298 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨727, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ p q : ℕ, 1299 = p + q * OMA.S_oeis_a219052.c 1299 ∧ 2 * q ≤ 1299 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨257, 521, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ p q : ℕ, 1300 = p + q * OMA.S_oeis_a219052.c 1300 ∧ 2 * q ≤ 1300 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨653, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ p q : ℕ, 1301 = p + q * OMA.S_oeis_a219052.c 1301 ∧ 2 * q ≤ 1301 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨103, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ p q : ℕ, 1302 = p + q * OMA.S_oeis_a219052.c 1302 ∧ 2 * q ≤ 1302 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨659, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ p q : ℕ, 1303 = p + q * OMA.S_oeis_a219052.c 1303 ∧ 2 * q ≤ 1303 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 457, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ p q : ℕ, 1304 = p + q * OMA.S_oeis_a219052.c 1304 ∧ 2 * q ≤ 1304 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨757, 547, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ p q : ℕ, 1305 = p + q * OMA.S_oeis_a219052.c 1305 ∧ 2 * q ≤ 1305 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 479, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ p q : ℕ, 1306 = p + q * OMA.S_oeis_a219052.c 1306 ∧ 2 * q ≤ 1306 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨659, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ p q : ℕ, 1307 = p + q * OMA.S_oeis_a219052.c 1307 ∧ 2 * q ≤ 1307 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨181, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ p q : ℕ, 1308 = p + q * OMA.S_oeis_a219052.c 1308 ∧ 2 * q ≤ 1308 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨701, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ p q : ℕ, 1309 = p + q * OMA.S_oeis_a219052.c 1309 ∧ 2 * q ≤ 1309 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ p q : ℕ, 1310 = p + q * OMA.S_oeis_a219052.c 1310 ∧ 2 * q ≤ 1310 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨691, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ p q : ℕ, 1311 = p + q * OMA.S_oeis_a219052.c 1311 ∧ 2 * q ≤ 1311 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨269, 521, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ p q : ℕ, 1312 = p + q * OMA.S_oeis_a219052.c 1312 ∧ 2 * q ≤ 1312 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨659, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ p q : ℕ, 1313 = p + q * OMA.S_oeis_a219052.c 1313 ∧ 2 * q ≤ 1313 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ p q : ℕ, 1314 = p + q * OMA.S_oeis_a219052.c 1314 ∧ 2 * q ≤ 1314 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨743, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ p q : ℕ, 1315 = p + q * OMA.S_oeis_a219052.c 1315 ∧ 2 * q ≤ 1315 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨269, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ p q : ℕ, 1316 = p + q * OMA.S_oeis_a219052.c 1316 ∧ 2 * q ≤ 1316 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨907, 409, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ p q : ℕ, 1317 = p + q * OMA.S_oeis_a219052.c 1317 ∧ 2 * q ≤ 1317 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨223, 547, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ p q : ℕ, 1318 = p + q * OMA.S_oeis_a219052.c 1318 ∧ 2 * q ≤ 1318 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨659, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ p q : ℕ, 1319 = p + q * OMA.S_oeis_a219052.c 1319 ∧ 2 * q ≤ 1319 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨37, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ p q : ℕ, 1320 = p + q * OMA.S_oeis_a219052.c 1320 ∧ 2 * q ≤ 1320 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨743, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ p q : ℕ, 1321 = p + q * OMA.S_oeis_a219052.c 1321 ∧ 2 * q ≤ 1321 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 541, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 : ∃ p q : ℕ, 1322 = p + q * OMA.S_oeis_a219052.c 1322 ∧ 2 * q ≤ 1322 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨883, 439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ p q : ℕ, 1323 = p + q * OMA.S_oeis_a219052.c 1323 ∧ 2 * q ≤ 1323 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ p q : ℕ, 1324 = p + q * OMA.S_oeis_a219052.c 1324 ∧ 2 * q ≤ 1324 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨821, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ p q : ℕ, 1325 = p + q * OMA.S_oeis_a219052.c 1325 ∧ 2 * q ≤ 1325 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨283, 521, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ p q : ℕ, 1326 = p + q * OMA.S_oeis_a219052.c 1326 ∧ 2 * q ≤ 1326 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ p q : ℕ, 1327 = p + q * OMA.S_oeis_a219052.c 1327 ∧ 2 * q ≤ 1327 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨281, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ p q : ℕ, 1328 = p + q * OMA.S_oeis_a219052.c 1328 ∧ 2 * q ≤ 1328 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨787, 541, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ p q : ℕ, 1329 = p + q * OMA.S_oeis_a219052.c 1329 ∧ 2 * q ≤ 1329 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨127, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ p q : ℕ, 1330 = p + q * OMA.S_oeis_a219052.c 1330 ∧ 2 * q ≤ 1330 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨683, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ p q : ℕ, 1331 = p + q * OMA.S_oeis_a219052.c 1331 ∧ 2 * q ≤ 1331 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 449, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ p q : ℕ, 1332 = p + q * OMA.S_oeis_a219052.c 1332 ∧ 2 * q ≤ 1332 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨691, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ p q : ℕ, 1333 = p + q * OMA.S_oeis_a219052.c 1333 ∧ 2 * q ≤ 1333 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨191, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ p q : ℕ, 1334 = p + q * OMA.S_oeis_a219052.c 1334 ∧ 2 * q ≤ 1334 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨967, 367, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ p q : ℕ, 1335 = p + q * OMA.S_oeis_a219052.c 1335 ∧ 2 * q ≤ 1335 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ p q : ℕ, 1336 = p + q * OMA.S_oeis_a219052.c 1336 ∧ 2 * q ≤ 1336 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨677, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ p q : ℕ, 1337 = p + q * OMA.S_oeis_a219052.c 1337 ∧ 2 * q ≤ 1337 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨331, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ p q : ℕ, 1338 = p + q * OMA.S_oeis_a219052.c 1338 ∧ 2 * q ≤ 1338 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨719, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ p q : ℕ, 1339 = p + q * OMA.S_oeis_a219052.c 1339 ∧ 2 * q ≤ 1339 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ p q : ℕ, 1340 = p + q * OMA.S_oeis_a219052.c 1340 ∧ 2 * q ≤ 1340 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨727, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ p q : ℕ, 1341 = p + q * OMA.S_oeis_a219052.c 1341 ∧ 2 * q ≤ 1341 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨199, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ p q : ℕ, 1342 = p + q * OMA.S_oeis_a219052.c 1342 ∧ 2 * q ≤ 1342 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨701, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ p q : ℕ, 1343 = p + q * OMA.S_oeis_a219052.c 1343 ∧ 2 * q ≤ 1343 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨157, 593, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ p q : ℕ, 1344 = p + q * OMA.S_oeis_a219052.c 1344 ∧ 2 * q ≤ 1344 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨727, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ p q : ℕ, 1345 = p + q * OMA.S_oeis_a219052.c 1345 ∧ 2 * q ≤ 1345 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ p q : ℕ, 1346 = p + q * OMA.S_oeis_a219052.c 1346 ∧ 2 * q ≤ 1346 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨727, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ p q : ℕ, 1347 = p + q * OMA.S_oeis_a219052.c 1347 ∧ 2 * q ≤ 1347 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨233, 557, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ p q : ℕ, 1348 = p + q * OMA.S_oeis_a219052.c 1348 ∧ 2 * q ≤ 1348 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨881, 467, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ p q : ℕ, 1349 = p + q * OMA.S_oeis_a219052.c 1349 ∧ 2 * q ≤ 1349 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 521, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ p q : ℕ, 1350 = p + q * OMA.S_oeis_a219052.c 1350 ∧ 2 * q ≤ 1350 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨743, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 : ∃ p q : ℕ, 1351 = p + q * OMA.S_oeis_a219052.c 1351 ∧ 2 * q ≤ 1351 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨257, 547, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ p q : ℕ, 1352 = p + q * OMA.S_oeis_a219052.c 1352 ∧ 2 * q ≤ 1352 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨709, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ p q : ℕ, 1353 = p + q * OMA.S_oeis_a219052.c 1353 ∧ 2 * q ≤ 1353 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 557, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ p q : ℕ, 1354 = p + q * OMA.S_oeis_a219052.c 1354 ∧ 2 * q ≤ 1354 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨701, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ p q : ℕ, 1355 = p + q * OMA.S_oeis_a219052.c 1355 ∧ 2 * q ≤ 1355 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 521, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ p q : ℕ, 1356 = p + q * OMA.S_oeis_a219052.c 1356 ∧ 2 * q ≤ 1356 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨683, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ p q : ℕ, 1357 = p + q * OMA.S_oeis_a219052.c 1357 ∧ 2 * q ≤ 1357 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨131, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ p q : ℕ, 1358 = p + q * OMA.S_oeis_a219052.c 1358 ∧ 2 * q ≤ 1358 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨727, 631, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ p q : ℕ, 1359 = p + q * OMA.S_oeis_a219052.c 1359 ∧ 2 * q ≤ 1359 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 541, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ p q : ℕ, 1360 = p + q * OMA.S_oeis_a219052.c 1360 ∧ 2 * q ≤ 1360 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨719, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ p q : ℕ, 1361 = p + q * OMA.S_oeis_a219052.c 1361 ∧ 2 * q ≤ 1361 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨223, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ p q : ℕ, 1362 = p + q * OMA.S_oeis_a219052.c 1362 ∧ 2 * q ≤ 1362 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨719, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ p q : ℕ, 1363 = p + q * OMA.S_oeis_a219052.c 1363 ∧ 2 * q ≤ 1363 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 487, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ p q : ℕ, 1364 = p + q * OMA.S_oeis_a219052.c 1364 ∧ 2 * q ≤ 1364 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨691, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ p q : ℕ, 1365 = p + q * OMA.S_oeis_a219052.c 1365 ∧ 2 * q ≤ 1365 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨283, 541, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ p q : ℕ, 1366 = p + q * OMA.S_oeis_a219052.c 1366 ∧ 2 * q ≤ 1366 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 383, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ p q : ℕ, 1367 = p + q * OMA.S_oeis_a219052.c 1367 ∧ 2 * q ≤ 1367 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨241, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ p q : ℕ, 1368 = p + q * OMA.S_oeis_a219052.c 1368 ∧ 2 * q ≤ 1368 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨751, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ p q : ℕ, 1369 = p + q * OMA.S_oeis_a219052.c 1369 ∧ 2 * q ≤ 1369 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨167, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ p q : ℕ, 1370 = p + q * OMA.S_oeis_a219052.c 1370 ∧ 2 * q ≤ 1370 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 547, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 : ∃ p q : ℕ, 1371 = p + q * OMA.S_oeis_a219052.c 1371 ∧ 2 * q ≤ 1371 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨257, 557, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ p q : ℕ, 1372 = p + q * OMA.S_oeis_a219052.c 1372 ∧ 2 * q ≤ 1372 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨941, 431, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ p q : ℕ, 1373 = p + q * OMA.S_oeis_a219052.c 1373 ∧ 2 * q ≤ 1373 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨331, 521, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ p q : ℕ, 1374 = p + q * OMA.S_oeis_a219052.c 1374 ∧ 2 * q ≤ 1374 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨701, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ p q : ℕ, 1375 = p + q * OMA.S_oeis_a219052.c 1375 ∧ 2 * q ≤ 1375 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨233, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ p q : ℕ, 1376 = p + q * OMA.S_oeis_a219052.c 1376 ∧ 2 * q ≤ 1376 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨733, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ p q : ℕ, 1377 = p + q * OMA.S_oeis_a219052.c 1377 ∧ 2 * q ≤ 1377 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 557, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ p q : ℕ, 1378 = p + q * OMA.S_oeis_a219052.c 1378 ∧ 2 * q ≤ 1378 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨761, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ p q : ℕ, 1379 = p + q * OMA.S_oeis_a219052.c 1379 ∧ 2 * q ≤ 1379 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨241, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ p q : ℕ, 1380 = p + q * OMA.S_oeis_a219052.c 1380 ∧ 2 * q ≤ 1380 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨719, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ p q : ℕ, 1381 = p + q * OMA.S_oeis_a219052.c 1381 ∧ 2 * q ≤ 1381 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨179, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ p q : ℕ, 1382 = p + q * OMA.S_oeis_a219052.c 1382 ∧ 2 * q ≤ 1382 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨751, 631, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ p q : ℕ, 1383 = p + q * OMA.S_oeis_a219052.c 1383 ∧ 2 * q ≤ 1383 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨181, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ p q : ℕ, 1384 = p + q * OMA.S_oeis_a219052.c 1384 ∧ 2 * q ≤ 1384 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨701, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ p q : ℕ, 1385 = p + q * OMA.S_oeis_a219052.c 1385 ∧ 2 * q ≤ 1385 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨211, 587, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ p q : ℕ, 1386 = p + q * OMA.S_oeis_a219052.c 1386 ∧ 2 * q ≤ 1386 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ p q : ℕ, 1387 = p + q * OMA.S_oeis_a219052.c 1387 ∧ 2 * q ≤ 1387 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 547, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ p q : ℕ, 1388 = p + q * OMA.S_oeis_a219052.c 1388 ∧ 2 * q ≤ 1388 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1021, 367, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ p q : ℕ, 1389 = p + q * OMA.S_oeis_a219052.c 1389 ∧ 2 * q ≤ 1389 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 479, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ p q : ℕ, 1390 = p + q * OMA.S_oeis_a219052.c 1390 ∧ 2 * q ≤ 1390 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨743, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ p q : ℕ, 1391 = p + q * OMA.S_oeis_a219052.c 1391 ∧ 2 * q ≤ 1391 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 557, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ p q : ℕ, 1392 = p + q * OMA.S_oeis_a219052.c 1392 ∧ 2 * q ≤ 1392 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨719, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ p q : ℕ, 1393 = p + q * OMA.S_oeis_a219052.c 1393 ∧ 2 * q ≤ 1393 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨251, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ p q : ℕ, 1394 = p + q * OMA.S_oeis_a219052.c 1394 ∧ 2 * q ≤ 1394 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ p q : ℕ, 1395 = p + q * OMA.S_oeis_a219052.c 1395 ∧ 2 * q ≤ 1395 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨241, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ p q : ℕ, 1396 = p + q * OMA.S_oeis_a219052.c 1396 ∧ 2 * q ≤ 1396 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨743, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ p q : ℕ, 1397 = p + q * OMA.S_oeis_a219052.c 1397 ∧ 2 * q ≤ 1397 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨163, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ p q : ℕ, 1398 = p + q * OMA.S_oeis_a219052.c 1398 ∧ 2 * q ≤ 1398 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨739, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ p q : ℕ, 1399 = p + q * OMA.S_oeis_a219052.c 1399 ∧ 2 * q ≤ 1399 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨197, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ p q : ℕ, 1400 = p + q * OMA.S_oeis_a219052.c 1400 ∧ 2 * q ≤ 1400 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨757, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ p q : ℕ, 1401 = p + q * OMA.S_oeis_a219052.c 1401 ∧ 2 * q ≤ 1401 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ p q : ℕ, 1402 = p + q * OMA.S_oeis_a219052.c 1402 ∧ 2 * q ≤ 1402 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨701, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ p q : ℕ, 1403 = p + q * OMA.S_oeis_a219052.c 1403 ∧ 2 * q ≤ 1403 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ p q : ℕ, 1404 = p + q * OMA.S_oeis_a219052.c 1404 ∧ 2 * q ≤ 1404 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨727, 677, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ p q : ℕ, 1405 = p + q * OMA.S_oeis_a219052.c 1405 ∧ 2 * q ≤ 1405 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨167, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ p q : ℕ, 1406 = p + q * OMA.S_oeis_a219052.c 1406 ∧ 2 * q ≤ 1406 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨859, 547, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ p q : ℕ, 1407 = p + q * OMA.S_oeis_a219052.c 1407 ∧ 2 * q ≤ 1407 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨233, 587, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ p q : ℕ, 1408 = p + q * OMA.S_oeis_a219052.c 1408 ∧ 2 * q ≤ 1408 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨977, 431, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ p q : ℕ, 1409 = p + q * OMA.S_oeis_a219052.c 1409 ∧ 2 * q ≤ 1409 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨283, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ p q : ℕ, 1410 = p + q * OMA.S_oeis_a219052.c 1410 ∧ 2 * q ≤ 1410 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨751, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ p q : ℕ, 1411 = p + q * OMA.S_oeis_a219052.c 1411 ∧ 2 * q ≤ 1411 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨257, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ p q : ℕ, 1412 = p + q * OMA.S_oeis_a219052.c 1412 ∧ 2 * q ≤ 1412 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨739, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ p q : ℕ, 1413 = p + q * OMA.S_oeis_a219052.c 1413 ∧ 2 * q ≤ 1413 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨271, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ p q : ℕ, 1414 = p + q * OMA.S_oeis_a219052.c 1414 ∧ 2 * q ≤ 1414 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨773, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ p q : ℕ, 1415 = p + q * OMA.S_oeis_a219052.c 1415 ∧ 2 * q ≤ 1415 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ p q : ℕ, 1416 = p + q * OMA.S_oeis_a219052.c 1416 ∧ 2 * q ≤ 1416 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨739, 677, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ p q : ℕ, 1417 = p + q * OMA.S_oeis_a219052.c 1417 ∧ 2 * q ≤ 1417 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨191, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ p q : ℕ, 1418 = p + q * OMA.S_oeis_a219052.c 1418 ∧ 2 * q ≤ 1418 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1009, 409, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ p q : ℕ, 1419 = p + q * OMA.S_oeis_a219052.c 1419 ∧ 2 * q ≤ 1419 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ p q : ℕ, 1420 = p + q * OMA.S_oeis_a219052.c 1420 ∧ 2 * q ≤ 1420 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨761, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ p q : ℕ, 1421 = p + q * OMA.S_oeis_a219052.c 1421 ∧ 2 * q ≤ 1421 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨283, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ p q : ℕ, 1422 = p + q * OMA.S_oeis_a219052.c 1422 ∧ 2 * q ≤ 1422 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨821, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ p q : ℕ, 1423 = p + q * OMA.S_oeis_a219052.c 1423 ∧ 2 * q ≤ 1423 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨281, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ p q : ℕ, 1424 = p + q * OMA.S_oeis_a219052.c 1424 ∧ 2 * q ≤ 1424 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨751, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ p q : ℕ, 1425 = p + q * OMA.S_oeis_a219052.c 1425 ∧ 2 * q ≤ 1425 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 557, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ p q : ℕ, 1426 = p + q * OMA.S_oeis_a219052.c 1426 ∧ 2 * q ≤ 1426 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨863, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ p q : ℕ, 1427 = p + q * OMA.S_oeis_a219052.c 1427 ∧ 2 * q ≤ 1427 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 557, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ p q : ℕ, 1428 = p + q * OMA.S_oeis_a219052.c 1428 ∧ 2 * q ≤ 1428 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨769, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ p q : ℕ, 1429 = p + q * OMA.S_oeis_a219052.c 1429 ∧ 2 * q ≤ 1429 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 541, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ p q : ℕ, 1430 = p + q * OMA.S_oeis_a219052.c 1430 ∧ 2 * q ≤ 1430 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨739, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ p q : ℕ, 1431 = p + q * OMA.S_oeis_a219052.c 1431 ∧ 2 * q ≤ 1431 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ p q : ℕ, 1432 = p + q * OMA.S_oeis_a219052.c 1432 ∧ 2 * q ≤ 1432 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨773, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ p q : ℕ, 1433 = p + q * OMA.S_oeis_a219052.c 1433 ∧ 2 * q ≤ 1433 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨151, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ p q : ℕ, 1434 = p + q * OMA.S_oeis_a219052.c 1434 ∧ 2 * q ≤ 1434 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨761, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ p q : ℕ, 1435 = p + q * OMA.S_oeis_a219052.c 1435 ∧ 2 * q ≤ 1435 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨233, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ p q : ℕ, 1436 = p + q * OMA.S_oeis_a219052.c 1436 ∧ 2 * q ≤ 1436 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ p q : ℕ, 1437 = p + q * OMA.S_oeis_a219052.c 1437 ∧ 2 * q ≤ 1437 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ p q : ℕ, 1438 = p + q * OMA.S_oeis_a219052.c 1438 ∧ 2 * q ≤ 1438 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨947, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ p q : ℕ, 1439 = p + q * OMA.S_oeis_a219052.c 1439 ∧ 2 * q ≤ 1439 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨241, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ p q : ℕ, 1440 = p + q * OMA.S_oeis_a219052.c 1440 ∧ 2 * q ≤ 1440 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨757, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ p q : ℕ, 1441 = p + q * OMA.S_oeis_a219052.c 1441 ∧ 2 * q ≤ 1441 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ p q : ℕ, 1442 = p + q * OMA.S_oeis_a219052.c 1442 ∧ 2 * q ≤ 1442 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨769, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ p q : ℕ, 1443 = p + q * OMA.S_oeis_a219052.c 1443 ∧ 2 * q ≤ 1443 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ p q : ℕ, 1444 = p + q * OMA.S_oeis_a219052.c 1444 ∧ 2 * q ≤ 1444 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨797, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ p q : ℕ, 1445 = p + q * OMA.S_oeis_a219052.c 1445 ∧ 2 * q ≤ 1445 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ p q : ℕ, 1446 = p + q * OMA.S_oeis_a219052.c 1446 ∧ 2 * q ≤ 1446 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨773, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ p q : ℕ, 1447 = p + q * OMA.S_oeis_a219052.c 1447 ∧ 2 * q ≤ 1447 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ p q : ℕ, 1448 = p + q * OMA.S_oeis_a219052.c 1448 ∧ 2 * q ≤ 1448 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨877, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ p q : ℕ, 1449 = p + q * OMA.S_oeis_a219052.c 1449 ∧ 2 * q ≤ 1449 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ p q : ℕ, 1450 = p + q * OMA.S_oeis_a219052.c 1450 ∧ 2 * q ≤ 1450 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨797, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 : ∃ p q : ℕ, 1451 = p + q * OMA.S_oeis_a219052.c 1451 ∧ 2 * q ≤ 1451 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 521, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ p q : ℕ, 1452 = p + q * OMA.S_oeis_a219052.c 1452 ∧ 2 * q ≤ 1452 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨881, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ p q : ℕ, 1453 = p + q * OMA.S_oeis_a219052.c 1453 ∧ 2 * q ≤ 1453 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ p q : ℕ, 1454 = p + q * OMA.S_oeis_a219052.c 1454 ∧ 2 * q ≤ 1454 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 631, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 : ∃ p q : ℕ, 1455 = p + q * OMA.S_oeis_a219052.c 1455 ∧ 2 * q ≤ 1455 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨257, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 : ∃ p q : ℕ, 1456 = p + q * OMA.S_oeis_a219052.c 1456 ∧ 2 * q ≤ 1456 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨773, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 : ∃ p q : ℕ, 1457 = p + q * OMA.S_oeis_a219052.c 1457 ∧ 2 * q ≤ 1457 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨151, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 : ∃ p q : ℕ, 1458 = p + q * OMA.S_oeis_a219052.c 1458 ∧ 2 * q ≤ 1458 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨797, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 : ∃ p q : ℕ, 1459 = p + q * OMA.S_oeis_a219052.c 1459 ∧ 2 * q ≤ 1459 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨257, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 : ∃ p q : ℕ, 1460 = p + q * OMA.S_oeis_a219052.c 1460 ∧ 2 * q ≤ 1460 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨733, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 : ∃ p q : ℕ, 1461 = p + q * OMA.S_oeis_a219052.c 1461 ∧ 2 * q ≤ 1461 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 : ∃ p q : ℕ, 1462 = p + q * OMA.S_oeis_a219052.c 1462 ∧ 2 * q ≤ 1462 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨953, 509, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 : ∃ p q : ℕ, 1463 = p + q * OMA.S_oeis_a219052.c 1463 ∧ 2 * q ≤ 1463 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨157, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 : ∃ p q : ℕ, 1464 = p + q * OMA.S_oeis_a219052.c 1464 ∧ 2 * q ≤ 1464 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨787, 677, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 : ∃ p q : ℕ, 1465 = p + q * OMA.S_oeis_a219052.c 1465 ∧ 2 * q ≤ 1465 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨251, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 : ∃ p q : ℕ, 1466 = p + q * OMA.S_oeis_a219052.c 1466 ∧ 2 * q ≤ 1466 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨739, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 : ∃ p q : ℕ, 1467 = p + q * OMA.S_oeis_a219052.c 1467 ∧ 2 * q ≤ 1467 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 : ∃ p q : ℕ, 1468 = p + q * OMA.S_oeis_a219052.c 1468 ∧ 2 * q ≤ 1468 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨809, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 : ∃ p q : ℕ, 1469 = p + q * OMA.S_oeis_a219052.c 1469 ∧ 2 * q ≤ 1469 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨271, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 : ∃ p q : ℕ, 1470 = p + q * OMA.S_oeis_a219052.c 1470 ∧ 2 * q ≤ 1470 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨769, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 : ∃ p q : ℕ, 1471 = p + q * OMA.S_oeis_a219052.c 1471 ∧ 2 * q ≤ 1471 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 541, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 : ∃ p q : ℕ, 1472 = p + q * OMA.S_oeis_a219052.c 1472 ∧ 2 * q ≤ 1472 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨739, 733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ p q : ℕ, 1473 = p + q * OMA.S_oeis_a219052.c 1473 ∧ 2 * q ≤ 1473 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ p q : ℕ, 1474 = p + q * OMA.S_oeis_a219052.c 1474 ∧ 2 * q ≤ 1474 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨797, 677, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ p q : ℕ, 1475 = p + q * OMA.S_oeis_a219052.c 1475 ∧ 2 * q ≤ 1475 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ p q : ℕ, 1476 = p + q * OMA.S_oeis_a219052.c 1476 ∧ 2 * q ≤ 1476 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ p q : ℕ, 1477 = p + q * OMA.S_oeis_a219052.c 1477 ∧ 2 * q ≤ 1477 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨251, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ p q : ℕ, 1478 = p + q * OMA.S_oeis_a219052.c 1478 ∧ 2 * q ≤ 1478 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨739, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ p q : ℕ, 1479 = p + q * OMA.S_oeis_a219052.c 1479 ∧ 2 * q ≤ 1479 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 593, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ p q : ℕ, 1480 = p + q * OMA.S_oeis_a219052.c 1480 ∧ 2 * q ≤ 1480 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨797, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ p q : ℕ, 1481 = p + q * OMA.S_oeis_a219052.c 1481 ∧ 2 * q ≤ 1481 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 557, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ p q : ℕ, 1482 = p + q * OMA.S_oeis_a219052.c 1482 ∧ 2 * q ≤ 1482 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨809, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ p q : ℕ, 1483 = p + q * OMA.S_oeis_a219052.c 1483 ∧ 2 * q ≤ 1483 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨269, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ p q : ℕ, 1484 = p + q * OMA.S_oeis_a219052.c 1484 ∧ 2 * q ≤ 1484 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨757, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ p q : ℕ, 1485 = p + q * OMA.S_oeis_a219052.c 1485 ∧ 2 * q ≤ 1485 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨331, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ p q : ℕ, 1486 = p + q * OMA.S_oeis_a219052.c 1486 ∧ 2 * q ≤ 1486 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨743, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ p q : ℕ, 1487 = p + q * OMA.S_oeis_a219052.c 1487 ∧ 2 * q ≤ 1487 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 587, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ p q : ℕ, 1488 = p + q * OMA.S_oeis_a219052.c 1488 ∧ 2 * q ≤ 1488 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨769, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ p q : ℕ, 1489 = p + q * OMA.S_oeis_a219052.c 1489 ∧ 2 * q ≤ 1489 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ p q : ℕ, 1490 = p + q * OMA.S_oeis_a219052.c 1490 ∧ 2 * q ≤ 1490 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨859, 631, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ p q : ℕ, 1491 = p + q * OMA.S_oeis_a219052.c 1491 ∧ 2 * q ≤ 1491 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ p q : ℕ, 1492 = p + q * OMA.S_oeis_a219052.c 1492 ∧ 2 * q ≤ 1492 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨773, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ p q : ℕ, 1493 = p + q * OMA.S_oeis_a219052.c 1493 ∧ 2 * q ≤ 1493 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ p q : ℕ, 1494 = p + q * OMA.S_oeis_a219052.c 1494 ∧ 2 * q ≤ 1494 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨811, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ p q : ℕ, 1495 = p + q * OMA.S_oeis_a219052.c 1495 ∧ 2 * q ≤ 1495 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨281, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ p q : ℕ, 1496 = p + q * OMA.S_oeis_a219052.c 1496 ∧ 2 * q ≤ 1496 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨757, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ p q : ℕ, 1497 = p + q * OMA.S_oeis_a219052.c 1497 ∧ 2 * q ≤ 1497 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨271, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ p q : ℕ, 1498 = p + q * OMA.S_oeis_a219052.c 1498 ∧ 2 * q ≤ 1498 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨857, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ p q : ℕ, 1499 = p + q * OMA.S_oeis_a219052.c 1499 ∧ 2 * q ≤ 1499 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨97, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ p q : ℕ, 1500 = p + q * OMA.S_oeis_a219052.c 1500 ∧ 2 * q ≤ 1500 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨757, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 : ∃ p q : ℕ, 1501 = p + q * OMA.S_oeis_a219052.c 1501 ∧ 2 * q ≤ 1501 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ p q : ℕ, 1502 = p + q * OMA.S_oeis_a219052.c 1502 ∧ 2 * q ≤ 1502 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨811, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ p q : ℕ, 1503 = p + q * OMA.S_oeis_a219052.c 1503 ∧ 2 * q ≤ 1503 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ p q : ℕ, 1504 = p + q * OMA.S_oeis_a219052.c 1504 ∧ 2 * q ≤ 1504 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨857, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ p q : ℕ, 1505 = p + q * OMA.S_oeis_a219052.c 1505 ∧ 2 * q ≤ 1505 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ p q : ℕ, 1506 = p + q * OMA.S_oeis_a219052.c 1506 ∧ 2 * q ≤ 1506 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨787, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ p q : ℕ, 1507 = p + q * OMA.S_oeis_a219052.c 1507 ∧ 2 * q ≤ 1507 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ p q : ℕ, 1508 = p + q * OMA.S_oeis_a219052.c 1508 ∧ 2 * q ≤ 1508 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨769, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ p q : ℕ, 1509 = p + q * OMA.S_oeis_a219052.c 1509 ∧ 2 * q ≤ 1509 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨227, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ p q : ℕ, 1510 = p + q * OMA.S_oeis_a219052.c 1510 ∧ 2 * q ≤ 1510 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨827, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ p q : ℕ, 1511 = p + q * OMA.S_oeis_a219052.c 1511 ∧ 2 * q ≤ 1511 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ p q : ℕ, 1512 = p + q * OMA.S_oeis_a219052.c 1512 ∧ 2 * q ≤ 1512 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨829, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ p q : ℕ, 1513 = p + q * OMA.S_oeis_a219052.c 1513 ∧ 2 * q ≤ 1513 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 547, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ p q : ℕ, 1514 = p + q * OMA.S_oeis_a219052.c 1514 ∧ 2 * q ≤ 1514 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨757, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ p q : ℕ, 1515 = p + q * OMA.S_oeis_a219052.c 1515 ∧ 2 * q ≤ 1515 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ p q : ℕ, 1516 = p + q * OMA.S_oeis_a219052.c 1516 ∧ 2 * q ≤ 1516 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1013, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ p q : ℕ, 1517 = p + q * OMA.S_oeis_a219052.c 1517 ∧ 2 * q ≤ 1517 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨283, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ p q : ℕ, 1518 = p + q * OMA.S_oeis_a219052.c 1518 ∧ 2 * q ≤ 1518 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨877, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ p q : ℕ, 1519 = p + q * OMA.S_oeis_a219052.c 1519 ∧ 2 * q ≤ 1519 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ p q : ℕ, 1520 = p + q * OMA.S_oeis_a219052.c 1520 ∧ 2 * q ≤ 1520 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨859, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ p q : ℕ, 1521 = p + q * OMA.S_oeis_a219052.c 1521 ∧ 2 * q ≤ 1521 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ p q : ℕ, 1522 = p + q * OMA.S_oeis_a219052.c 1522 ∧ 2 * q ≤ 1522 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 503, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ p q : ℕ, 1523 = p + q * OMA.S_oeis_a219052.c 1523 ∧ 2 * q ≤ 1523 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨349, 587, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ p q : ℕ, 1524 = p + q * OMA.S_oeis_a219052.c 1524 ∧ 2 * q ≤ 1524 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨773, 751, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ p q : ℕ, 1525 = p + q * OMA.S_oeis_a219052.c 1525 ∧ 2 * q ≤ 1525 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ p q : ℕ, 1526 = p + q * OMA.S_oeis_a219052.c 1526 ∧ 2 * q ≤ 1526 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨769, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ p q : ℕ, 1527 = p + q * OMA.S_oeis_a219052.c 1527 ∧ 2 * q ≤ 1527 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ p q : ℕ, 1528 = p + q * OMA.S_oeis_a219052.c 1528 ∧ 2 * q ≤ 1528 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨881, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ p q : ℕ, 1529 = p + q * OMA.S_oeis_a219052.c 1529 ∧ 2 * q ≤ 1529 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨223, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ p q : ℕ, 1530 = p + q * OMA.S_oeis_a219052.c 1530 ∧ 2 * q ≤ 1530 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨797, 733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ p q : ℕ, 1531 = p + q * OMA.S_oeis_a219052.c 1531 ∧ 2 * q ≤ 1531 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ p q : ℕ, 1532 = p + q * OMA.S_oeis_a219052.c 1532 ∧ 2 * q ≤ 1532 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ p q : ℕ, 1533 = p + q * OMA.S_oeis_a219052.c 1533 ∧ 2 * q ≤ 1533 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 593, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ p q : ℕ, 1534 = p + q * OMA.S_oeis_a219052.c 1534 ∧ 2 * q ≤ 1534 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨881, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ p q : ℕ, 1535 = p + q * OMA.S_oeis_a219052.c 1535 ∧ 2 * q ≤ 1535 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ p q : ℕ, 1536 = p + q * OMA.S_oeis_a219052.c 1536 ∧ 2 * q ≤ 1536 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨797, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ p q : ℕ, 1537 = p + q * OMA.S_oeis_a219052.c 1537 ∧ 2 * q ≤ 1537 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨191, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ p q : ℕ, 1538 = p + q * OMA.S_oeis_a219052.c 1538 ∧ 2 * q ≤ 1538 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨811, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ p q : ℕ, 1539 = p + q * OMA.S_oeis_a219052.c 1539 ∧ 2 * q ≤ 1539 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ p q : ℕ, 1540 = p + q * OMA.S_oeis_a219052.c 1540 ∧ 2 * q ≤ 1540 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨857, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ p q : ℕ, 1541 = p + q * OMA.S_oeis_a219052.c 1541 ∧ 2 * q ≤ 1541 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ p q : ℕ, 1542 = p + q * OMA.S_oeis_a219052.c 1542 ∧ 2 * q ≤ 1542 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨809, 733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ p q : ℕ, 1543 = p + q * OMA.S_oeis_a219052.c 1543 ∧ 2 * q ≤ 1543 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨257, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ p q : ℕ, 1544 = p + q * OMA.S_oeis_a219052.c 1544 ∧ 2 * q ≤ 1544 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨787, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ p q : ℕ, 1545 = p + q * OMA.S_oeis_a219052.c 1545 ∧ 2 * q ≤ 1545 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ p q : ℕ, 1546 = p + q * OMA.S_oeis_a219052.c 1546 ∧ 2 * q ≤ 1546 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨827, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ p q : ℕ, 1547 = p + q * OMA.S_oeis_a219052.c 1547 ∧ 2 * q ≤ 1547 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 587, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ p q : ℕ, 1548 = p + q * OMA.S_oeis_a219052.c 1548 ∧ 2 * q ≤ 1548 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨821, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ p q : ℕ, 1549 = p + q * OMA.S_oeis_a219052.c 1549 ∧ 2 * q ≤ 1549 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ p q : ℕ, 1550 = p + q * OMA.S_oeis_a219052.c 1550 ∧ 2 * q ≤ 1550 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨811, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ p q : ℕ, 1551 = p + q * OMA.S_oeis_a219052.c 1551 ∧ 2 * q ≤ 1551 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ p q : ℕ, 1552 = p + q * OMA.S_oeis_a219052.c 1552 ∧ 2 * q ≤ 1552 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨809, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ p q : ℕ, 1553 = p + q * OMA.S_oeis_a219052.c 1553 ∧ 2 * q ≤ 1553 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 587, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ p q : ℕ, 1554 = p + q * OMA.S_oeis_a219052.c 1554 ∧ 2 * q ≤ 1554 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨907, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ p q : ℕ, 1555 = p + q * OMA.S_oeis_a219052.c 1555 ∧ 2 * q ≤ 1555 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ p q : ℕ, 1556 = p + q * OMA.S_oeis_a219052.c 1556 ∧ 2 * q ≤ 1556 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ p q : ℕ, 1557 = p + q * OMA.S_oeis_a219052.c 1557 ∧ 2 * q ≤ 1557 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨359, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ p q : ℕ, 1558 = p + q * OMA.S_oeis_a219052.c 1558 ∧ 2 * q ≤ 1558 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨857, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ p q : ℕ, 1559 = p + q * OMA.S_oeis_a219052.c 1559 ∧ 2 * q ≤ 1559 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ p q : ℕ, 1560 = p + q * OMA.S_oeis_a219052.c 1560 ∧ 2 * q ≤ 1560 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨887, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ p q : ℕ, 1561 = p + q * OMA.S_oeis_a219052.c 1561 ∧ 2 * q ≤ 1561 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ p q : ℕ, 1562 = p + q * OMA.S_oeis_a219052.c 1562 ∧ 2 * q ≤ 1562 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ p q : ℕ, 1563 = p + q * OMA.S_oeis_a219052.c 1563 ∧ 2 * q ≤ 1563 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ p q : ℕ, 1564 = p + q * OMA.S_oeis_a219052.c 1564 ∧ 2 * q ≤ 1564 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨977, 587, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ p q : ℕ, 1565 = p + q * OMA.S_oeis_a219052.c 1565 ∧ 2 * q ≤ 1565 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨331, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ p q : ℕ, 1566 = p + q * OMA.S_oeis_a219052.c 1566 ∧ 2 * q ≤ 1566 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ p q : ℕ, 1567 = p + q * OMA.S_oeis_a219052.c 1567 ∧ 2 * q ≤ 1567 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨281, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ p q : ℕ, 1568 = p + q * OMA.S_oeis_a219052.c 1568 ∧ 2 * q ≤ 1568 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨811, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ p q : ℕ, 1569 = p + q * OMA.S_oeis_a219052.c 1569 ∧ 2 * q ≤ 1569 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 631, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ p q : ℕ, 1570 = p + q * OMA.S_oeis_a219052.c 1570 ∧ 2 * q ≤ 1570 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨827, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ p q : ℕ, 1571 = p + q * OMA.S_oeis_a219052.c 1571 ∧ 2 * q ≤ 1571 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ p q : ℕ, 1572 = p + q * OMA.S_oeis_a219052.c 1572 ∧ 2 * q ≤ 1572 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨911, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ p q : ℕ, 1573 = p + q * OMA.S_oeis_a219052.c 1573 ∧ 2 * q ≤ 1573 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨227, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ p q : ℕ, 1574 = p + q * OMA.S_oeis_a219052.c 1574 ∧ 2 * q ≤ 1574 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨967, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ p q : ℕ, 1575 = p + q * OMA.S_oeis_a219052.c 1575 ∧ 2 * q ≤ 1575 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨401, 587, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ p q : ℕ, 1576 = p + q * OMA.S_oeis_a219052.c 1576 ∧ 2 * q ≤ 1576 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨857, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ p q : ℕ, 1577 = p + q * OMA.S_oeis_a219052.c 1577 ∧ 2 * q ≤ 1577 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ p q : ℕ, 1578 = p + q * OMA.S_oeis_a219052.c 1578 ∧ 2 * q ≤ 1578 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨821, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ p q : ℕ, 1579 = p + q * OMA.S_oeis_a219052.c 1579 ∧ 2 * q ≤ 1579 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨233, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ p q : ℕ, 1580 = p + q * OMA.S_oeis_a219052.c 1580 ∧ 2 * q ≤ 1580 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1033, 547, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ p q : ℕ, 1581 = p + q * OMA.S_oeis_a219052.c 1581 ∧ 2 * q ≤ 1581 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ p q : ℕ, 1582 = p + q * OMA.S_oeis_a219052.c 1582 ∧ 2 * q ≤ 1582 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ p q : ℕ, 1583 = p + q * OMA.S_oeis_a219052.c 1583 ∧ 2 * q ≤ 1583 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ p q : ℕ, 1584 = p + q * OMA.S_oeis_a219052.c 1584 ∧ 2 * q ≤ 1584 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨797, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ p q : ℕ, 1585 = p + q * OMA.S_oeis_a219052.c 1585 ∧ 2 * q ≤ 1585 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ p q : ℕ, 1586 = p + q * OMA.S_oeis_a219052.c 1586 ∧ 2 * q ≤ 1586 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨853, 733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ p q : ℕ, 1587 = p + q * OMA.S_oeis_a219052.c 1587 ∧ 2 * q ≤ 1587 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ p q : ℕ, 1588 = p + q * OMA.S_oeis_a219052.c 1588 ∧ 2 * q ≤ 1588 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨911, 677, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ p q : ℕ, 1589 = p + q * OMA.S_oeis_a219052.c 1589 ∧ 2 * q ≤ 1589 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ p q : ℕ, 1590 = p + q * OMA.S_oeis_a219052.c 1590 ∧ 2 * q ≤ 1590 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨971, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ p q : ℕ, 1591 = p + q * OMA.S_oeis_a219052.c 1591 ∧ 2 * q ≤ 1591 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨269, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ p q : ℕ, 1592 = p + q * OMA.S_oeis_a219052.c 1592 ∧ 2 * q ≤ 1592 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨853, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ p q : ℕ, 1593 = p + q * OMA.S_oeis_a219052.c 1593 ∧ 2 * q ≤ 1593 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ p q : ℕ, 1594 = p + q * OMA.S_oeis_a219052.c 1594 ∧ 2 * q ≤ 1594 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨797, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ p q : ℕ, 1595 = p + q * OMA.S_oeis_a219052.c 1595 ∧ 2 * q ≤ 1595 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 587, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ p q : ℕ, 1596 = p + q * OMA.S_oeis_a219052.c 1596 ∧ 2 * q ≤ 1596 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨823, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ p q : ℕ, 1597 = p + q * OMA.S_oeis_a219052.c 1597 ∧ 2 * q ≤ 1597 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨251, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ p q : ℕ, 1598 = p + q * OMA.S_oeis_a219052.c 1598 ∧ 2 * q ≤ 1598 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨829, 769, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ p q : ℕ, 1599 = p + q * OMA.S_oeis_a219052.c 1599 ∧ 2 * q ≤ 1599 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ p q : ℕ, 1600 = p + q * OMA.S_oeis_a219052.c 1600 ∧ 2 * q ≤ 1600 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨827, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 : ∃ p q : ℕ, 1601 = p + q * OMA.S_oeis_a219052.c 1601 ∧ 2 * q ≤ 1601 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ p q : ℕ, 1602 = p + q * OMA.S_oeis_a219052.c 1602 ∧ 2 * q ≤ 1602 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨829, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ p q : ℕ, 1603 = p + q * OMA.S_oeis_a219052.c 1603 ∧ 2 * q ≤ 1603 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ p q : ℕ, 1604 = p + q * OMA.S_oeis_a219052.c 1604 ∧ 2 * q ≤ 1604 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨877, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ p q : ℕ, 1605 = p + q * OMA.S_oeis_a219052.c 1605 ∧ 2 * q ≤ 1605 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨251, 677, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ p q : ℕ, 1606 = p + q * OMA.S_oeis_a219052.c 1606 ∧ 2 * q ≤ 1606 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨863, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ p q : ℕ, 1607 = p + q * OMA.S_oeis_a219052.c 1607 ∧ 2 * q ≤ 1607 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ p q : ℕ, 1608 = p + q * OMA.S_oeis_a219052.c 1608 ∧ 2 * q ≤ 1608 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 557, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ p q : ℕ, 1609 = p + q * OMA.S_oeis_a219052.c 1609 ∧ 2 * q ≤ 1609 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨467, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ p q : ℕ, 1610 = p + q * OMA.S_oeis_a219052.c 1610 ∧ 2 * q ≤ 1610 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨967, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ p q : ℕ, 1611 = p + q * OMA.S_oeis_a219052.c 1611 ∧ 2 * q ≤ 1611 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ p q : ℕ, 1612 = p + q * OMA.S_oeis_a219052.c 1612 ∧ 2 * q ≤ 1612 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨929, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ p q : ℕ, 1613 = p + q * OMA.S_oeis_a219052.c 1613 ∧ 2 * q ≤ 1613 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨487, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ p q : ℕ, 1614 = p + q * OMA.S_oeis_a219052.c 1614 ∧ 2 * q ≤ 1614 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨827, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ p q : ℕ, 1615 = p + q * OMA.S_oeis_a219052.c 1615 ∧ 2 * q ≤ 1615 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ p q : ℕ, 1616 = p + q * OMA.S_oeis_a219052.c 1616 ∧ 2 * q ≤ 1616 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨997, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ p q : ℕ, 1617 = p + q * OMA.S_oeis_a219052.c 1617 ∧ 2 * q ≤ 1617 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ p q : ℕ, 1618 = p + q * OMA.S_oeis_a219052.c 1618 ∧ 2 * q ≤ 1618 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨821, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ p q : ℕ, 1619 = p + q * OMA.S_oeis_a219052.c 1619 ∧ 2 * q ≤ 1619 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨97, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ p q : ℕ, 1620 = p + q * OMA.S_oeis_a219052.c 1620 ∧ 2 * q ≤ 1620 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨863, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ p q : ℕ, 1621 = p + q * OMA.S_oeis_a219052.c 1621 ∧ 2 * q ≤ 1621 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ p q : ℕ, 1622 = p + q * OMA.S_oeis_a219052.c 1622 ∧ 2 * q ≤ 1622 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨811, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ p q : ℕ, 1623 = p + q * OMA.S_oeis_a219052.c 1623 ∧ 2 * q ≤ 1623 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ p q : ℕ, 1624 = p + q * OMA.S_oeis_a219052.c 1624 ∧ 2 * q ≤ 1624 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨827, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ p q : ℕ, 1625 = p + q * OMA.S_oeis_a219052.c 1625 ∧ 2 * q ≤ 1625 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨223, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ p q : ℕ, 1626 = p + q * OMA.S_oeis_a219052.c 1626 ∧ 2 * q ≤ 1626 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨829, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ p q : ℕ, 1627 = p + q * OMA.S_oeis_a219052.c 1627 ∧ 2 * q ≤ 1627 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨173, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ p q : ℕ, 1628 = p + q * OMA.S_oeis_a219052.c 1628 ∧ 2 * q ≤ 1628 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨859, 769, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ p q : ℕ, 1629 = p + q * OMA.S_oeis_a219052.c 1629 ∧ 2 * q ≤ 1629 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ p q : ℕ, 1630 = p + q * OMA.S_oeis_a219052.c 1630 ∧ 2 * q ≤ 1630 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨821, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ p q : ℕ, 1631 = p + q * OMA.S_oeis_a219052.c 1631 ∧ 2 * q ≤ 1631 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ p q : ℕ, 1632 = p + q * OMA.S_oeis_a219052.c 1632 ∧ 2 * q ≤ 1632 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨821, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ p q : ℕ, 1633 = p + q * OMA.S_oeis_a219052.c 1633 ∧ 2 * q ≤ 1633 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ p q : ℕ, 1634 = p + q * OMA.S_oeis_a219052.c 1634 ∧ 2 * q ≤ 1634 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨877, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ p q : ℕ, 1635 = p + q * OMA.S_oeis_a219052.c 1635 ∧ 2 * q ≤ 1635 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ p q : ℕ, 1636 = p + q * OMA.S_oeis_a219052.c 1636 ∧ 2 * q ≤ 1636 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨953, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ p q : ℕ, 1637 = p + q * OMA.S_oeis_a219052.c 1637 ∧ 2 * q ≤ 1637 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 587, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ p q : ℕ, 1638 = p + q * OMA.S_oeis_a219052.c 1638 ∧ 2 * q ≤ 1638 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨937, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ p q : ℕ, 1639 = p + q * OMA.S_oeis_a219052.c 1639 ∧ 2 * q ≤ 1639 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ p q : ℕ, 1640 = p + q * OMA.S_oeis_a219052.c 1640 ∧ 2 * q ≤ 1640 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨853, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ p q : ℕ, 1641 = p + q * OMA.S_oeis_a219052.c 1641 ∧ 2 * q ≤ 1641 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨359, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ p q : ℕ, 1642 = p + q * OMA.S_oeis_a219052.c 1642 ∧ 2 * q ≤ 1642 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨881, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ p q : ℕ, 1643 = p + q * OMA.S_oeis_a219052.c 1643 ∧ 2 * q ≤ 1643 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ p q : ℕ, 1644 = p + q * OMA.S_oeis_a219052.c 1644 ∧ 2 * q ≤ 1644 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨883, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ p q : ℕ, 1645 = p + q * OMA.S_oeis_a219052.c 1645 ∧ 2 * q ≤ 1645 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ p q : ℕ, 1646 = p + q * OMA.S_oeis_a219052.c 1646 ∧ 2 * q ≤ 1646 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1039, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ p q : ℕ, 1647 = p + q * OMA.S_oeis_a219052.c 1647 ∧ 2 * q ≤ 1647 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨353, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ p q : ℕ, 1648 = p + q * OMA.S_oeis_a219052.c 1648 ∧ 2 * q ≤ 1648 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨827, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ p q : ℕ, 1649 = p + q * OMA.S_oeis_a219052.c 1649 ∧ 2 * q ≤ 1649 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨331, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ p q : ℕ, 1650 = p + q * OMA.S_oeis_a219052.c 1650 ∧ 2 * q ≤ 1650 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨863, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ p q : ℕ, 1651 = p + q * OMA.S_oeis_a219052.c 1651 ∧ 2 * q ≤ 1651 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 631, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 : ∃ p q : ℕ, 1652 = p + q * OMA.S_oeis_a219052.c 1652 ∧ 2 * q ≤ 1652 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨829, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 : ∃ p q : ℕ, 1653 = p + q * OMA.S_oeis_a219052.c 1653 ∧ 2 * q ≤ 1653 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨151, 751, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 : ∃ p q : ℕ, 1654 = p + q * OMA.S_oeis_a219052.c 1654 ∧ 2 * q ≤ 1654 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨827, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 : ∃ p q : ℕ, 1655 = p + q * OMA.S_oeis_a219052.c 1655 ∧ 2 * q ≤ 1655 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 : ∃ p q : ℕ, 1656 = p + q * OMA.S_oeis_a219052.c 1656 ∧ 2 * q ≤ 1656 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨887, 769, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 : ∃ p q : ℕ, 1657 = p + q * OMA.S_oeis_a219052.c 1657 ∧ 2 * q ≤ 1657 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 : ∃ p q : ℕ, 1658 = p + q * OMA.S_oeis_a219052.c 1658 ∧ 2 * q ≤ 1658 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨829, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 : ∃ p q : ℕ, 1659 = p + q * OMA.S_oeis_a219052.c 1659 ∧ 2 * q ≤ 1659 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 : ∃ p q : ℕ, 1660 = p + q * OMA.S_oeis_a219052.c 1660 ∧ 2 * q ≤ 1660 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1013, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 : ∃ p q : ℕ, 1661 = p + q * OMA.S_oeis_a219052.c 1661 ∧ 2 * q ≤ 1661 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨67, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 : ∃ p q : ℕ, 1662 = p + q * OMA.S_oeis_a219052.c 1662 ∧ 2 * q ≤ 1662 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨853, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 : ∃ p q : ℕ, 1663 = p + q * OMA.S_oeis_a219052.c 1663 ∧ 2 * q ≤ 1663 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 : ∃ p q : ℕ, 1664 = p + q * OMA.S_oeis_a219052.c 1664 ∧ 2 * q ≤ 1664 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨907, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 : ∃ p q : ℕ, 1665 = p + q * OMA.S_oeis_a219052.c 1665 ∧ 2 * q ≤ 1665 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨467, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 : ∃ p q : ℕ, 1666 = p + q * OMA.S_oeis_a219052.c 1666 ∧ 2 * q ≤ 1666 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨839, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 : ∃ p q : ℕ, 1667 = p + q * OMA.S_oeis_a219052.c 1667 ∧ 2 * q ≤ 1667 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ p q : ℕ, 1668 = p + q * OMA.S_oeis_a219052.c 1668 ∧ 2 * q ≤ 1668 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨859, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ p q : ℕ, 1669 = p + q * OMA.S_oeis_a219052.c 1669 ∧ 2 * q ≤ 1669 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ p q : ℕ, 1670 = p + q * OMA.S_oeis_a219052.c 1670 ∧ 2 * q ≤ 1670 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 : ∃ p q : ℕ, 1671 = p + q * OMA.S_oeis_a219052.c 1671 ∧ 2 * q ≤ 1671 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨349, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ p q : ℕ, 1672 = p + q * OMA.S_oeis_a219052.c 1672 ∧ 2 * q ≤ 1672 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨911, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ p q : ℕ, 1673 = p + q * OMA.S_oeis_a219052.c 1673 ∧ 2 * q ≤ 1673 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ p q : ℕ, 1674 = p + q * OMA.S_oeis_a219052.c 1674 ∧ 2 * q ≤ 1674 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨947, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ p q : ℕ, 1675 = p + q * OMA.S_oeis_a219052.c 1675 ∧ 2 * q ≤ 1675 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨353, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ p q : ℕ, 1676 = p + q * OMA.S_oeis_a219052.c 1676 ∧ 2 * q ≤ 1676 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨853, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ p q : ℕ, 1677 = p + q * OMA.S_oeis_a219052.c 1677 ∧ 2 * q ≤ 1677 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ p q : ℕ, 1678 = p + q * OMA.S_oeis_a219052.c 1678 ∧ 2 * q ≤ 1678 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨839, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ p q : ℕ, 1679 = p + q * OMA.S_oeis_a219052.c 1679 ∧ 2 * q ≤ 1679 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ p q : ℕ, 1680 = p + q * OMA.S_oeis_a219052.c 1680 ∧ 2 * q ≤ 1680 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨857, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ p q : ℕ, 1681 = p + q * OMA.S_oeis_a219052.c 1681 ∧ 2 * q ≤ 1681 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨443, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ p q : ℕ, 1682 = p + q * OMA.S_oeis_a219052.c 1682 ∧ 2 * q ≤ 1682 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨853, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ p q : ℕ, 1683 = p + q * OMA.S_oeis_a219052.c 1683 ∧ 2 * q ≤ 1683 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ p q : ℕ, 1684 = p + q * OMA.S_oeis_a219052.c 1684 ∧ 2 * q ≤ 1684 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨887, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ p q : ℕ, 1685 = p + q * OMA.S_oeis_a219052.c 1685 ∧ 2 * q ≤ 1685 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ p q : ℕ, 1686 = p + q * OMA.S_oeis_a219052.c 1686 ∧ 2 * q ≤ 1686 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨857, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ p q : ℕ, 1687 = p + q * OMA.S_oeis_a219052.c 1687 ∧ 2 * q ≤ 1687 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨173, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ p q : ℕ, 1688 = p + q * OMA.S_oeis_a219052.c 1688 ∧ 2 * q ≤ 1688 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨859, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ p q : ℕ, 1689 = p + q * OMA.S_oeis_a219052.c 1689 ∧ 2 * q ≤ 1689 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨251, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ p q : ℕ, 1690 = p + q * OMA.S_oeis_a219052.c 1690 ∧ 2 * q ≤ 1690 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨881, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ p q : ℕ, 1691 = p + q * OMA.S_oeis_a219052.c 1691 ∧ 2 * q ≤ 1691 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ p q : ℕ, 1692 = p + q * OMA.S_oeis_a219052.c 1692 ∧ 2 * q ≤ 1692 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ p q : ℕ, 1693 = p + q * OMA.S_oeis_a219052.c 1693 ∧ 2 * q ≤ 1693 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ p q : ℕ, 1694 = p + q * OMA.S_oeis_a219052.c 1694 ∧ 2 * q ≤ 1694 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨883, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ p q : ℕ, 1695 = p + q * OMA.S_oeis_a219052.c 1695 ∧ 2 * q ≤ 1695 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ p q : ℕ, 1696 = p + q * OMA.S_oeis_a219052.c 1696 ∧ 2 * q ≤ 1696 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1013, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ p q : ℕ, 1697 = p + q * OMA.S_oeis_a219052.c 1697 ∧ 2 * q ≤ 1697 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨331, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ p q : ℕ, 1698 = p + q * OMA.S_oeis_a219052.c 1698 ∧ 2 * q ≤ 1698 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨887, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ p q : ℕ, 1699 = p + q * OMA.S_oeis_a219052.c 1699 ∧ 2 * q ≤ 1699 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨353, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ p q : ℕ, 1700 = p + q * OMA.S_oeis_a219052.c 1700 ∧ 2 * q ≤ 1700 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨877, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 : ∃ p q : ℕ, 1701 = p + q * OMA.S_oeis_a219052.c 1701 ∧ 2 * q ≤ 1701 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 : ∃ p q : ℕ, 1702 = p + q * OMA.S_oeis_a219052.c 1702 ∧ 2 * q ≤ 1702 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨881, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 : ∃ p q : ℕ, 1703 = p + q * OMA.S_oeis_a219052.c 1703 ∧ 2 * q ≤ 1703 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 : ∃ p q : ℕ, 1704 = p + q * OMA.S_oeis_a219052.c 1704 ∧ 2 * q ≤ 1704 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨877, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 : ∃ p q : ℕ, 1705 = p + q * OMA.S_oeis_a219052.c 1705 ∧ 2 * q ≤ 1705 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨359, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 : ∃ p q : ℕ, 1706 = p + q * OMA.S_oeis_a219052.c 1706 ∧ 2 * q ≤ 1706 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 643, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 : ∃ p q : ℕ, 1707 = p + q * OMA.S_oeis_a219052.c 1707 ∧ 2 * q ≤ 1707 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨353, 677, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 : ∃ p q : ℕ, 1708 = p + q * OMA.S_oeis_a219052.c 1708 ∧ 2 * q ≤ 1708 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨881, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 : ∃ p q : ℕ, 1709 = p + q * OMA.S_oeis_a219052.c 1709 ∧ 2 * q ≤ 1709 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨163, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 : ∃ p q : ℕ, 1710 = p + q * OMA.S_oeis_a219052.c 1710 ∧ 2 * q ≤ 1710 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨857, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 : ∃ p q : ℕ, 1711 = p + q * OMA.S_oeis_a219052.c 1711 ∧ 2 * q ≤ 1711 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 : ∃ p q : ℕ, 1712 = p + q * OMA.S_oeis_a219052.c 1712 ∧ 2 * q ≤ 1712 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨883, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 : ∃ p q : ℕ, 1713 = p + q * OMA.S_oeis_a219052.c 1713 ∧ 2 * q ≤ 1713 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 : ∃ p q : ℕ, 1714 = p + q * OMA.S_oeis_a219052.c 1714 ∧ 2 * q ≤ 1714 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨857, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 : ∃ p q : ℕ, 1715 = p + q * OMA.S_oeis_a219052.c 1715 ∧ 2 * q ≤ 1715 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 : ∃ p q : ℕ, 1716 = p + q * OMA.S_oeis_a219052.c 1716 ∧ 2 * q ≤ 1716 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨877, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 : ∃ p q : ℕ, 1717 = p + q * OMA.S_oeis_a219052.c 1717 ∧ 2 * q ≤ 1717 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 : ∃ p q : ℕ, 1718 = p + q * OMA.S_oeis_a219052.c 1718 ∧ 2 * q ≤ 1718 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 487, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 : ∃ p q : ℕ, 1719 = p + q * OMA.S_oeis_a219052.c 1719 ∧ 2 * q ≤ 1719 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 : ∃ p q : ℕ, 1720 = p + q * OMA.S_oeis_a219052.c 1720 ∧ 2 * q ≤ 1720 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨863, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 : ∃ p q : ℕ, 1721 = p + q * OMA.S_oeis_a219052.c 1721 ∧ 2 * q ≤ 1721 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨283, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 : ∃ p q : ℕ, 1722 = p + q * OMA.S_oeis_a219052.c 1722 ∧ 2 * q ≤ 1722 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨911, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 : ∃ p q : ℕ, 1723 = p + q * OMA.S_oeis_a219052.c 1723 ∧ 2 * q ≤ 1723 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨269, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 : ∃ p q : ℕ, 1724 = p + q * OMA.S_oeis_a219052.c 1724 ∧ 2 * q ≤ 1724 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨937, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 : ∃ p q : ℕ, 1725 = p + q * OMA.S_oeis_a219052.c 1725 ∧ 2 * q ≤ 1725 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 : ∃ p q : ℕ, 1726 = p + q * OMA.S_oeis_a219052.c 1726 ∧ 2 * q ≤ 1726 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨953, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 : ∃ p q : ℕ, 1727 = p + q * OMA.S_oeis_a219052.c 1727 ∧ 2 * q ≤ 1727 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨601, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 : ∃ p q : ℕ, 1728 = p + q * OMA.S_oeis_a219052.c 1728 ∧ 2 * q ≤ 1728 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨919, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 : ∃ p q : ℕ, 1729 = p + q * OMA.S_oeis_a219052.c 1729 ∧ 2 * q ≤ 1729 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 : ∃ p q : ℕ, 1730 = p + q * OMA.S_oeis_a219052.c 1730 ∧ 2 * q ≤ 1730 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨907, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 : ∃ p q : ℕ, 1731 = p + q * OMA.S_oeis_a219052.c 1731 ∧ 2 * q ≤ 1731 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨349, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 : ∃ p q : ℕ, 1732 = p + q * OMA.S_oeis_a219052.c 1732 ∧ 2 * q ≤ 1732 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨911, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 : ∃ p q : ℕ, 1733 = p + q * OMA.S_oeis_a219052.c 1733 ∧ 2 * q ≤ 1733 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨331, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 : ∃ p q : ℕ, 1734 = p + q * OMA.S_oeis_a219052.c 1734 ∧ 2 * q ≤ 1734 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨977, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 : ∃ p q : ℕ, 1735 = p + q * OMA.S_oeis_a219052.c 1735 ∧ 2 * q ≤ 1735 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 : ∃ p q : ℕ, 1736 = p + q * OMA.S_oeis_a219052.c 1736 ∧ 2 * q ≤ 1736 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨967, 769, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 : ∃ p q : ℕ, 1737 = p + q * OMA.S_oeis_a219052.c 1737 ∧ 2 * q ≤ 1737 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 : ∃ p q : ℕ, 1738 = p + q * OMA.S_oeis_a219052.c 1738 ∧ 2 * q ≤ 1738 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨929, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 : ∃ p q : ℕ, 1739 = p + q * OMA.S_oeis_a219052.c 1739 ∧ 2 * q ≤ 1739 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 : ∃ p q : ℕ, 1740 = p + q * OMA.S_oeis_a219052.c 1740 ∧ 2 * q ≤ 1740 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨911, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 : ∃ p q : ℕ, 1741 = p + q * OMA.S_oeis_a219052.c 1741 ∧ 2 * q ≤ 1741 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 : ∃ p q : ℕ, 1742 = p + q * OMA.S_oeis_a219052.c 1742 ∧ 2 * q ≤ 1742 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨883, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 : ∃ p q : ℕ, 1743 = p + q * OMA.S_oeis_a219052.c 1743 ∧ 2 * q ≤ 1743 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 : ∃ p q : ℕ, 1744 = p + q * OMA.S_oeis_a219052.c 1744 ∧ 2 * q ≤ 1744 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨887, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 : ∃ p q : ℕ, 1745 = p + q * OMA.S_oeis_a219052.c 1745 ∧ 2 * q ≤ 1745 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨199, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 : ∃ p q : ℕ, 1746 = p + q * OMA.S_oeis_a219052.c 1746 ∧ 2 * q ≤ 1746 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨937, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 : ∃ p q : ℕ, 1747 = p + q * OMA.S_oeis_a219052.c 1747 ∧ 2 * q ≤ 1747 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 : ∃ p q : ℕ, 1748 = p + q * OMA.S_oeis_a219052.c 1748 ∧ 2 * q ≤ 1748 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨937, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 : ∃ p q : ℕ, 1749 = p + q * OMA.S_oeis_a219052.c 1749 ∧ 2 * q ≤ 1749 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 : ∃ p q : ℕ, 1750 = p + q * OMA.S_oeis_a219052.c 1750 ∧ 2 * q ≤ 1750 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨911, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1751 : ∃ p q : ℕ, 1751 = p + q * OMA.S_oeis_a219052.c 1751 ∧ 2 * q ≤ 1751 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 : ∃ p q : ℕ, 1752 = p + q * OMA.S_oeis_a219052.c 1752 ∧ 2 * q ≤ 1752 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 769, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 : ∃ p q : ℕ, 1753 = p + q * OMA.S_oeis_a219052.c 1753 ∧ 2 * q ≤ 1753 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 : ∃ p q : ℕ, 1754 = p + q * OMA.S_oeis_a219052.c 1754 ∧ 2 * q ≤ 1754 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨997, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 : ∃ p q : ℕ, 1755 = p + q * OMA.S_oeis_a219052.c 1755 ∧ 2 * q ≤ 1755 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 : ∃ p q : ℕ, 1756 = p + q * OMA.S_oeis_a219052.c 1756 ∧ 2 * q ≤ 1756 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨929, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 : ∃ p q : ℕ, 1757 = p + q * OMA.S_oeis_a219052.c 1757 ∧ 2 * q ≤ 1757 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨271, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 : ∃ p q : ℕ, 1758 = p + q * OMA.S_oeis_a219052.c 1758 ∧ 2 * q ≤ 1758 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨947, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 : ∃ p q : ℕ, 1759 = p + q * OMA.S_oeis_a219052.c 1759 ∧ 2 * q ≤ 1759 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨521, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 : ∃ p q : ℕ, 1760 = p + q * OMA.S_oeis_a219052.c 1760 ∧ 2 * q ≤ 1760 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨907, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 : ∃ p q : ℕ, 1761 = p + q * OMA.S_oeis_a219052.c 1761 ∧ 2 * q ≤ 1761 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 : ∃ p q : ℕ, 1762 = p + q * OMA.S_oeis_a219052.c 1762 ∧ 2 * q ≤ 1762 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨941, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 : ∃ p q : ℕ, 1763 = p + q * OMA.S_oeis_a219052.c 1763 ∧ 2 * q ≤ 1763 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨397, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 : ∃ p q : ℕ, 1764 = p + q * OMA.S_oeis_a219052.c 1764 ∧ 2 * q ≤ 1764 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨953, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 : ∃ p q : ℕ, 1765 = p + q * OMA.S_oeis_a219052.c 1765 ∧ 2 * q ≤ 1765 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 631, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 : ∃ p q : ℕ, 1766 = p + q * OMA.S_oeis_a219052.c 1766 ∧ 2 * q ≤ 1766 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨907, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 : ∃ p q : ℕ, 1767 = p + q * OMA.S_oeis_a219052.c 1767 ∧ 2 * q ≤ 1767 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 : ∃ p q : ℕ, 1768 = p + q * OMA.S_oeis_a219052.c 1768 ∧ 2 * q ≤ 1768 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨911, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 : ∃ p q : ℕ, 1769 = p + q * OMA.S_oeis_a219052.c 1769 ∧ 2 * q ≤ 1769 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 : ∃ p q : ℕ, 1770 = p + q * OMA.S_oeis_a219052.c 1770 ∧ 2 * q ≤ 1770 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨947, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 : ∃ p q : ℕ, 1771 = p + q * OMA.S_oeis_a219052.c 1771 ∧ 2 * q ≤ 1771 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 : ∃ p q : ℕ, 1772 = p + q * OMA.S_oeis_a219052.c 1772 ∧ 2 * q ≤ 1772 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1039, 733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 : ∃ p q : ℕ, 1773 = p + q * OMA.S_oeis_a219052.c 1773 ∧ 2 * q ≤ 1773 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 : ∃ p q : ℕ, 1774 = p + q * OMA.S_oeis_a219052.c 1774 ∧ 2 * q ≤ 1774 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨947, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 : ∃ p q : ℕ, 1775 = p + q * OMA.S_oeis_a219052.c 1775 ∧ 2 * q ≤ 1775 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 : ∃ p q : ℕ, 1776 = p + q * OMA.S_oeis_a219052.c 1776 ∧ 2 * q ≤ 1776 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨919, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 : ∃ p q : ℕ, 1777 = p + q * OMA.S_oeis_a219052.c 1777 ∧ 2 * q ≤ 1777 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 : ∃ p q : ℕ, 1778 = p + q * OMA.S_oeis_a219052.c 1778 ∧ 2 * q ≤ 1778 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 : ∃ p q : ℕ, 1779 = p + q * OMA.S_oeis_a219052.c 1779 ∧ 2 * q ≤ 1779 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨541, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 : ∃ p q : ℕ, 1780 = p + q * OMA.S_oeis_a219052.c 1780 ∧ 2 * q ≤ 1780 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1097, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 : ∃ p q : ℕ, 1781 = p + q * OMA.S_oeis_a219052.c 1781 ∧ 2 * q ≤ 1781 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 : ∃ p q : ℕ, 1782 = p + q * OMA.S_oeis_a219052.c 1782 ∧ 2 * q ≤ 1782 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1109, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 : ∃ p q : ℕ, 1783 = p + q * OMA.S_oeis_a219052.c 1783 ∧ 2 * q ≤ 1783 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨269, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 : ∃ p q : ℕ, 1784 = p + q * OMA.S_oeis_a219052.c 1784 ∧ 2 * q ≤ 1784 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 : ∃ p q : ℕ, 1785 = p + q * OMA.S_oeis_a219052.c 1785 ∧ 2 * q ≤ 1785 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 : ∃ p q : ℕ, 1786 = p + q * OMA.S_oeis_a219052.c 1786 ∧ 2 * q ≤ 1786 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨929, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 : ∃ p q : ℕ, 1787 = p + q * OMA.S_oeis_a219052.c 1787 ∧ 2 * q ≤ 1787 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 : ∃ p q : ℕ, 1788 = p + q * OMA.S_oeis_a219052.c 1788 ∧ 2 * q ≤ 1788 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨977, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 : ∃ p q : ℕ, 1789 = p + q * OMA.S_oeis_a219052.c 1789 ∧ 2 * q ≤ 1789 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨167, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 : ∃ p q : ℕ, 1790 = p + q * OMA.S_oeis_a219052.c 1790 ∧ 2 * q ≤ 1790 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 : ∃ p q : ℕ, 1791 = p + q * OMA.S_oeis_a219052.c 1791 ∧ 2 * q ≤ 1791 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 : ∃ p q : ℕ, 1792 = p + q * OMA.S_oeis_a219052.c 1792 ∧ 2 * q ≤ 1792 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨911, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 : ∃ p q : ℕ, 1793 = p + q * OMA.S_oeis_a219052.c 1793 ∧ 2 * q ≤ 1793 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨139, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 : ∃ p q : ℕ, 1794 = p + q * OMA.S_oeis_a219052.c 1794 ∧ 2 * q ≤ 1794 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨907, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 : ∃ p q : ℕ, 1795 = p + q * OMA.S_oeis_a219052.c 1795 ∧ 2 * q ≤ 1795 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 : ∃ p q : ℕ, 1796 = p + q * OMA.S_oeis_a219052.c 1796 ∧ 2 * q ≤ 1796 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨937, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 : ∃ p q : ℕ, 1797 = p + q * OMA.S_oeis_a219052.c 1797 ∧ 2 * q ≤ 1797 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨251, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 : ∃ p q : ℕ, 1798 = p + q * OMA.S_oeis_a219052.c 1798 ∧ 2 * q ≤ 1798 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨911, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 : ∃ p q : ℕ, 1799 = p + q * OMA.S_oeis_a219052.c 1799 ∧ 2 * q ≤ 1799 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 : ∃ p q : ℕ, 1800 = p + q * OMA.S_oeis_a219052.c 1800 ∧ 2 * q ≤ 1800 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨941, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 : ∃ p q : ℕ, 1801 = p + q * OMA.S_oeis_a219052.c 1801 ∧ 2 * q ≤ 1801 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 : ∃ p q : ℕ, 1802 = p + q * OMA.S_oeis_a219052.c 1802 ∧ 2 * q ≤ 1802 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1129, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 : ∃ p q : ℕ, 1803 = p + q * OMA.S_oeis_a219052.c 1803 ∧ 2 * q ≤ 1803 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨349, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 : ∃ p q : ℕ, 1804 = p + q * OMA.S_oeis_a219052.c 1804 ∧ 2 * q ≤ 1804 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨947, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 : ∃ p q : ℕ, 1805 = p + q * OMA.S_oeis_a219052.c 1805 ∧ 2 * q ≤ 1805 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 : ∃ p q : ℕ, 1806 = p + q * OMA.S_oeis_a219052.c 1806 ∧ 2 * q ≤ 1806 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨953, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 : ∃ p q : ℕ, 1807 = p + q * OMA.S_oeis_a219052.c 1807 ∧ 2 * q ≤ 1807 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 : ∃ p q : ℕ, 1808 = p + q * OMA.S_oeis_a219052.c 1808 ∧ 2 * q ≤ 1808 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 : ∃ p q : ℕ, 1809 = p + q * OMA.S_oeis_a219052.c 1809 ∧ 2 * q ≤ 1809 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 : ∃ p q : ℕ, 1810 = p + q * OMA.S_oeis_a219052.c 1810 ∧ 2 * q ≤ 1810 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨929, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 : ∃ p q : ℕ, 1811 = p + q * OMA.S_oeis_a219052.c 1811 ∧ 2 * q ≤ 1811 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 : ∃ p q : ℕ, 1812 = p + q * OMA.S_oeis_a219052.c 1812 ∧ 2 * q ≤ 1812 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨991, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 : ∃ p q : ℕ, 1813 = p + q * OMA.S_oeis_a219052.c 1813 ∧ 2 * q ≤ 1813 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 : ∃ p q : ℕ, 1814 = p + q * OMA.S_oeis_a219052.c 1814 ∧ 2 * q ≤ 1814 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨937, 877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 : ∃ p q : ℕ, 1815 = p + q * OMA.S_oeis_a219052.c 1815 ∧ 2 * q ≤ 1815 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 : ∃ p q : ℕ, 1816 = p + q * OMA.S_oeis_a219052.c 1816 ∧ 2 * q ≤ 1816 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 : ∃ p q : ℕ, 1817 = p + q * OMA.S_oeis_a219052.c 1817 ∧ 2 * q ≤ 1817 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 : ∃ p q : ℕ, 1818 = p + q * OMA.S_oeis_a219052.c 1818 ∧ 2 * q ≤ 1818 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨911, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 : ∃ p q : ℕ, 1819 = p + q * OMA.S_oeis_a219052.c 1819 ∧ 2 * q ≤ 1819 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨353, 733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 : ∃ p q : ℕ, 1820 = p + q * OMA.S_oeis_a219052.c 1820 ∧ 2 * q ≤ 1820 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨967, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1821 : ∃ p q : ℕ, 1821 = p + q * OMA.S_oeis_a219052.c 1821 ∧ 2 * q ≤ 1821 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨227, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 : ∃ p q : ℕ, 1822 = p + q * OMA.S_oeis_a219052.c 1822 ∧ 2 * q ≤ 1822 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨941, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 : ∃ p q : ℕ, 1823 = p + q * OMA.S_oeis_a219052.c 1823 ∧ 2 * q ≤ 1823 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 : ∃ p q : ℕ, 1824 = p + q * OMA.S_oeis_a219052.c 1824 ∧ 2 * q ≤ 1824 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨967, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 : ∃ p q : ℕ, 1825 = p + q * OMA.S_oeis_a219052.c 1825 ∧ 2 * q ≤ 1825 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 : ∃ p q : ℕ, 1826 = p + q * OMA.S_oeis_a219052.c 1826 ∧ 2 * q ≤ 1826 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨919, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 : ∃ p q : ℕ, 1827 = p + q * OMA.S_oeis_a219052.c 1827 ∧ 2 * q ≤ 1827 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 : ∃ p q : ℕ, 1828 = p + q * OMA.S_oeis_a219052.c 1828 ∧ 2 * q ≤ 1828 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 677, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1829 : ∃ p q : ℕ, 1829 = p + q * OMA.S_oeis_a219052.c 1829 ∧ 2 * q ≤ 1829 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 : ∃ p q : ℕ, 1830 = p + q * OMA.S_oeis_a219052.c 1830 ∧ 2 * q ≤ 1830 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨947, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 : ∃ p q : ℕ, 1831 = p + q * OMA.S_oeis_a219052.c 1831 ∧ 2 * q ≤ 1831 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨353, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 : ∃ p q : ℕ, 1832 = p + q * OMA.S_oeis_a219052.c 1832 ∧ 2 * q ≤ 1832 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1021, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 : ∃ p q : ℕ, 1833 = p + q * OMA.S_oeis_a219052.c 1833 ∧ 2 * q ≤ 1833 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 : ∃ p q : ℕ, 1834 = p + q * OMA.S_oeis_a219052.c 1834 ∧ 2 * q ≤ 1834 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨977, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 : ∃ p q : ℕ, 1835 = p + q * OMA.S_oeis_a219052.c 1835 ∧ 2 * q ≤ 1835 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨109, 863, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 : ∃ p q : ℕ, 1836 = p + q * OMA.S_oeis_a219052.c 1836 ∧ 2 * q ≤ 1836 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1009, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 : ∃ p q : ℕ, 1837 = p + q * OMA.S_oeis_a219052.c 1837 ∧ 2 * q ≤ 1837 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨179, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 : ∃ p q : ℕ, 1838 = p + q * OMA.S_oeis_a219052.c 1838 ∧ 2 * q ≤ 1838 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 769, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 : ∃ p q : ℕ, 1839 = p + q * OMA.S_oeis_a219052.c 1839 ∧ 2 * q ≤ 1839 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 : ∃ p q : ℕ, 1840 = p + q * OMA.S_oeis_a219052.c 1840 ∧ 2 * q ≤ 1840 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨953, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 : ∃ p q : ℕ, 1841 = p + q * OMA.S_oeis_a219052.c 1841 ∧ 2 * q ≤ 1841 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨439, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 : ∃ p q : ℕ, 1842 = p + q * OMA.S_oeis_a219052.c 1842 ∧ 2 * q ≤ 1842 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 : ∃ p q : ℕ, 1843 = p + q * OMA.S_oeis_a219052.c 1843 ∧ 2 * q ≤ 1843 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨269, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 : ∃ p q : ℕ, 1844 = p + q * OMA.S_oeis_a219052.c 1844 ∧ 2 * q ≤ 1844 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨937, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 : ∃ p q : ℕ, 1845 = p + q * OMA.S_oeis_a219052.c 1845 ∧ 2 * q ≤ 1845 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 : ∃ p q : ℕ, 1846 = p + q * OMA.S_oeis_a219052.c 1846 ∧ 2 * q ≤ 1846 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1163, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 : ∃ p q : ℕ, 1847 = p + q * OMA.S_oeis_a219052.c 1847 ∧ 2 * q ≤ 1847 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨229, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 : ∃ p q : ℕ, 1848 = p + q * OMA.S_oeis_a219052.c 1848 ∧ 2 * q ≤ 1848 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨937, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 : ∃ p q : ℕ, 1849 = p + q * OMA.S_oeis_a219052.c 1849 ∧ 2 * q ≤ 1849 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 : ∃ p q : ℕ, 1850 = p + q * OMA.S_oeis_a219052.c 1850 ∧ 2 * q ≤ 1850 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨967, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 : ∃ p q : ℕ, 1851 = p + q * OMA.S_oeis_a219052.c 1851 ∧ 2 * q ≤ 1851 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 : ∃ p q : ℕ, 1852 = p + q * OMA.S_oeis_a219052.c 1852 ∧ 2 * q ≤ 1852 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨971, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1853 : ∃ p q : ℕ, 1853 = p + q * OMA.S_oeis_a219052.c 1853 ∧ 2 * q ≤ 1853 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 : ∃ p q : ℕ, 1854 = p + q * OMA.S_oeis_a219052.c 1854 ∧ 2 * q ≤ 1854 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨967, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1855 : ∃ p q : ℕ, 1855 = p + q * OMA.S_oeis_a219052.c 1855 ∧ 2 * q ≤ 1855 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨281, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 : ∃ p q : ℕ, 1856 = p + q * OMA.S_oeis_a219052.c 1856 ∧ 2 * q ≤ 1856 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨937, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1857 : ∃ p q : ℕ, 1857 = p + q * OMA.S_oeis_a219052.c 1857 ∧ 2 * q ≤ 1857 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 : ∃ p q : ℕ, 1858 = p + q * OMA.S_oeis_a219052.c 1858 ∧ 2 * q ≤ 1858 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨947, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1859 : ∃ p q : ℕ, 1859 = p + q * OMA.S_oeis_a219052.c 1859 ∧ 2 * q ≤ 1859 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 : ∃ p q : ℕ, 1860 = p + q * OMA.S_oeis_a219052.c 1860 ∧ 2 * q ≤ 1860 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨941, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1861 : ∃ p q : ℕ, 1861 = p + q * OMA.S_oeis_a219052.c 1861 ∧ 2 * q ≤ 1861 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨479, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 : ∃ p q : ℕ, 1862 = p + q * OMA.S_oeis_a219052.c 1862 ∧ 2 * q ≤ 1862 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1863 : ∃ p q : ℕ, 1863 = p + q * OMA.S_oeis_a219052.c 1863 ∧ 2 * q ≤ 1863 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 : ∃ p q : ℕ, 1864 = p + q * OMA.S_oeis_a219052.c 1864 ∧ 2 * q ≤ 1864 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨953, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1865 : ∃ p q : ℕ, 1865 = p + q * OMA.S_oeis_a219052.c 1865 ∧ 2 * q ≤ 1865 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 : ∃ p q : ℕ, 1866 = p + q * OMA.S_oeis_a219052.c 1866 ∧ 2 * q ≤ 1866 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1009, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1867 : ∃ p q : ℕ, 1867 = p + q * OMA.S_oeis_a219052.c 1867 ∧ 2 * q ≤ 1867 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 : ∃ p q : ℕ, 1868 = p + q * OMA.S_oeis_a219052.c 1868 ∧ 2 * q ≤ 1868 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1039, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1869 : ∃ p q : ℕ, 1869 = p + q * OMA.S_oeis_a219052.c 1869 ∧ 2 * q ≤ 1869 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 : ∃ p q : ℕ, 1870 = p + q * OMA.S_oeis_a219052.c 1870 ∧ 2 * q ≤ 1870 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1031, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1871 : ∃ p q : ℕ, 1871 = p + q * OMA.S_oeis_a219052.c 1871 ∧ 2 * q ≤ 1871 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 : ∃ p q : ℕ, 1872 = p + q * OMA.S_oeis_a219052.c 1872 ∧ 2 * q ≤ 1872 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1873 : ∃ p q : ℕ, 1873 = p + q * OMA.S_oeis_a219052.c 1873 ∧ 2 * q ≤ 1873 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨107, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 : ∃ p q : ℕ, 1874 = p + q * OMA.S_oeis_a219052.c 1874 ∧ 2 * q ≤ 1874 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨937, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1875 : ∃ p q : ℕ, 1875 = p + q * OMA.S_oeis_a219052.c 1875 ∧ 2 * q ≤ 1875 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 : ∃ p q : ℕ, 1876 = p + q * OMA.S_oeis_a219052.c 1876 ∧ 2 * q ≤ 1876 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1877 : ∃ p q : ℕ, 1877 = p + q * OMA.S_oeis_a219052.c 1877 ∧ 2 * q ≤ 1877 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨571, 653, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 : ∃ p q : ℕ, 1878 = p + q * OMA.S_oeis_a219052.c 1878 ∧ 2 * q ≤ 1878 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨991, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1879 : ∃ p q : ℕ, 1879 = p + q * OMA.S_oeis_a219052.c 1879 ∧ 2 * q ≤ 1879 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨401, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 : ∃ p q : ℕ, 1880 = p + q * OMA.S_oeis_a219052.c 1880 ∧ 2 * q ≤ 1880 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1021, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1881 : ∃ p q : ℕ, 1881 = p + q * OMA.S_oeis_a219052.c 1881 ∧ 2 * q ≤ 1881 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨619, 631, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 : ∃ p q : ℕ, 1882 = p + q * OMA.S_oeis_a219052.c 1882 ∧ 2 * q ≤ 1882 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨941, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1883 : ∃ p q : ℕ, 1883 = p + q * OMA.S_oeis_a219052.c 1883 ∧ 2 * q ≤ 1883 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 : ∃ p q : ℕ, 1884 = p + q * OMA.S_oeis_a219052.c 1884 ∧ 2 * q ≤ 1884 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨947, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1885 : ∃ p q : ℕ, 1885 = p + q * OMA.S_oeis_a219052.c 1885 ∧ 2 * q ≤ 1885 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨659, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 : ∃ p q : ℕ, 1886 = p + q * OMA.S_oeis_a219052.c 1886 ∧ 2 * q ≤ 1886 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨967, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1887 : ∃ p q : ℕ, 1887 = p + q * OMA.S_oeis_a219052.c 1887 ∧ 2 * q ≤ 1887 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 : ∃ p q : ℕ, 1888 = p + q * OMA.S_oeis_a219052.c 1888 ∧ 2 * q ≤ 1888 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨947, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1889 : ∃ p q : ℕ, 1889 = p + q * OMA.S_oeis_a219052.c 1889 ∧ 2 * q ≤ 1889 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨211, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 : ∃ p q : ℕ, 1890 = p + q * OMA.S_oeis_a219052.c 1890 ∧ 2 * q ≤ 1890 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1891 : ∃ p q : ℕ, 1891 = p + q * OMA.S_oeis_a219052.c 1891 ∧ 2 * q ≤ 1891 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨353, 769, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 : ∃ p q : ℕ, 1892 = p + q * OMA.S_oeis_a219052.c 1892 ∧ 2 * q ≤ 1892 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1009, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1893 : ∃ p q : ℕ, 1893 = p + q * OMA.S_oeis_a219052.c 1893 ∧ 2 * q ≤ 1893 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨251, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 : ∃ p q : ℕ, 1894 = p + q * OMA.S_oeis_a219052.c 1894 ∧ 2 * q ≤ 1894 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1277, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1895 : ∃ p q : ℕ, 1895 = p + q * OMA.S_oeis_a219052.c 1895 ∧ 2 * q ≤ 1895 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 : ∃ p q : ℕ, 1896 = p + q * OMA.S_oeis_a219052.c 1896 ∧ 2 * q ≤ 1896 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨967, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1897 : ∃ p q : ℕ, 1897 = p + q * OMA.S_oeis_a219052.c 1897 ∧ 2 * q ≤ 1897 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨359, 769, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 : ∃ p q : ℕ, 1898 = p + q * OMA.S_oeis_a219052.c 1898 ∧ 2 * q ≤ 1898 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1021, 877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1899 : ∃ p q : ℕ, 1899 = p + q * OMA.S_oeis_a219052.c 1899 ∧ 2 * q ≤ 1899 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 : ∃ p q : ℕ, 1900 = p + q * OMA.S_oeis_a219052.c 1900 ∧ 2 * q ≤ 1900 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1511, 389, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1901 : ∃ p q : ℕ, 1901 = p + q * OMA.S_oeis_a219052.c 1901 ∧ 2 * q ≤ 1901 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 : ∃ p q : ℕ, 1902 = p + q * OMA.S_oeis_a219052.c 1902 ∧ 2 * q ≤ 1902 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1903 : ∃ p q : ℕ, 1903 = p + q * OMA.S_oeis_a219052.c 1903 ∧ 2 * q ≤ 1903 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨257, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 : ∃ p q : ℕ, 1904 = p + q * OMA.S_oeis_a219052.c 1904 ∧ 2 * q ≤ 1904 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1291, 613, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1905 : ∃ p q : ℕ, 1905 = p + q * OMA.S_oeis_a219052.c 1905 ∧ 2 * q ≤ 1905 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨331, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 : ∃ p q : ℕ, 1906 = p + q * OMA.S_oeis_a219052.c 1906 ∧ 2 * q ≤ 1906 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1907 : ∃ p q : ℕ, 1907 = p + q * OMA.S_oeis_a219052.c 1907 ∧ 2 * q ≤ 1907 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 : ∃ p q : ℕ, 1908 = p + q * OMA.S_oeis_a219052.c 1908 ∧ 2 * q ≤ 1908 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨971, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1909 : ∃ p q : ℕ, 1909 = p + q * OMA.S_oeis_a219052.c 1909 ∧ 2 * q ≤ 1909 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 : ∃ p q : ℕ, 1910 = p + q * OMA.S_oeis_a219052.c 1910 ∧ 2 * q ≤ 1910 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1911 : ∃ p q : ℕ, 1911 = p + q * OMA.S_oeis_a219052.c 1911 ∧ 2 * q ≤ 1911 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 : ∃ p q : ℕ, 1912 = p + q * OMA.S_oeis_a219052.c 1912 ∧ 2 * q ≤ 1912 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1031, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1913 : ∃ p q : ℕ, 1913 = p + q * OMA.S_oeis_a219052.c 1913 ∧ 2 * q ≤ 1913 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 : ∃ p q : ℕ, 1914 = p + q * OMA.S_oeis_a219052.c 1914 ∧ 2 * q ≤ 1914 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨977, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1915 : ∃ p q : ℕ, 1915 = p + q * OMA.S_oeis_a219052.c 1915 ∧ 2 * q ≤ 1915 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨401, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 : ∃ p q : ℕ, 1916 = p + q * OMA.S_oeis_a219052.c 1916 ∧ 2 * q ≤ 1916 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨997, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1917 : ∃ p q : ℕ, 1917 = p + q * OMA.S_oeis_a219052.c 1917 ∧ 2 * q ≤ 1917 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 769, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 : ∃ p q : ℕ, 1918 = p + q * OMA.S_oeis_a219052.c 1918 ∧ 2 * q ≤ 1918 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1091, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1919 : ∃ p q : ℕ, 1919 = p + q * OMA.S_oeis_a219052.c 1919 ∧ 2 * q ≤ 1919 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 : ∃ p q : ℕ, 1920 = p + q * OMA.S_oeis_a219052.c 1920 ∧ 2 * q ≤ 1920 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1921 : ∃ p q : ℕ, 1921 = p + q * OMA.S_oeis_a219052.c 1921 ∧ 2 * q ≤ 1921 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 : ∃ p q : ℕ, 1922 = p + q * OMA.S_oeis_a219052.c 1922 ∧ 2 * q ≤ 1922 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1923 : ∃ p q : ℕ, 1923 = p + q * OMA.S_oeis_a219052.c 1923 ∧ 2 * q ≤ 1923 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 : ∃ p q : ℕ, 1924 = p + q * OMA.S_oeis_a219052.c 1924 ∧ 2 * q ≤ 1924 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨977, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1925 : ∃ p q : ℕ, 1925 = p + q * OMA.S_oeis_a219052.c 1925 ∧ 2 * q ≤ 1925 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 : ∃ p q : ℕ, 1926 = p + q * OMA.S_oeis_a219052.c 1926 ∧ 2 * q ≤ 1926 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨997, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1927 : ∃ p q : ℕ, 1927 = p + q * OMA.S_oeis_a219052.c 1927 ∧ 2 * q ≤ 1927 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 769, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 : ∃ p q : ℕ, 1928 = p + q * OMA.S_oeis_a219052.c 1928 ∧ 2 * q ≤ 1928 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1429, 499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1929 : ∃ p q : ℕ, 1929 = p + q * OMA.S_oeis_a219052.c 1929 ∧ 2 * q ≤ 1929 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 : ∃ p q : ℕ, 1930 = p + q * OMA.S_oeis_a219052.c 1930 ∧ 2 * q ≤ 1930 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨977, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1931 : ∃ p q : ℕ, 1931 = p + q * OMA.S_oeis_a219052.c 1931 ∧ 2 * q ≤ 1931 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 : ∃ p q : ℕ, 1932 = p + q * OMA.S_oeis_a219052.c 1932 ∧ 2 * q ≤ 1932 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1933 : ∃ p q : ℕ, 1933 = p + q * OMA.S_oeis_a219052.c 1933 ∧ 2 * q ≤ 1933 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨359, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 : ∃ p q : ℕ, 1934 = p + q * OMA.S_oeis_a219052.c 1934 ∧ 2 * q ≤ 1934 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1935 : ∃ p q : ℕ, 1935 = p + q * OMA.S_oeis_a219052.c 1935 ∧ 2 * q ≤ 1935 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 : ∃ p q : ℕ, 1936 = p + q * OMA.S_oeis_a219052.c 1936 ∧ 2 * q ≤ 1936 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1049, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1937 : ∃ p q : ℕ, 1937 = p + q * OMA.S_oeis_a219052.c 1937 ∧ 2 * q ≤ 1937 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨283, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 : ∃ p q : ℕ, 1938 = p + q * OMA.S_oeis_a219052.c 1938 ∧ 2 * q ≤ 1938 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨991, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1939 : ∃ p q : ℕ, 1939 = p + q * OMA.S_oeis_a219052.c 1939 ∧ 2 * q ≤ 1939 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨233, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 : ∃ p q : ℕ, 1940 = p + q * OMA.S_oeis_a219052.c 1940 ∧ 2 * q ≤ 1940 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1941 : ∃ p q : ℕ, 1941 = p + q * OMA.S_oeis_a219052.c 1941 ∧ 2 * q ≤ 1941 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 : ∃ p q : ℕ, 1942 = p + q * OMA.S_oeis_a219052.c 1942 ∧ 2 * q ≤ 1942 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1373, 569, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1943 : ∃ p q : ℕ, 1943 = p + q * OMA.S_oeis_a219052.c 1943 ∧ 2 * q ≤ 1943 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨397, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 : ∃ p q : ℕ, 1944 = p + q * OMA.S_oeis_a219052.c 1944 ∧ 2 * q ≤ 1944 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨977, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1945 : ∃ p q : ℕ, 1945 = p + q * OMA.S_oeis_a219052.c 1945 ∧ 2 * q ≤ 1945 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨467, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 : ∃ p q : ℕ, 1946 = p + q * OMA.S_oeis_a219052.c 1946 ∧ 2 * q ≤ 1946 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1483, 463, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1947 : ∃ p q : ℕ, 1947 = p + q * OMA.S_oeis_a219052.c 1947 ∧ 2 * q ≤ 1947 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 : ∃ p q : ℕ, 1948 = p + q * OMA.S_oeis_a219052.c 1948 ∧ 2 * q ≤ 1948 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1061, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1949 : ∃ p q : ℕ, 1949 = p + q * OMA.S_oeis_a219052.c 1949 ∧ 2 * q ≤ 1949 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨331, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 : ∃ p q : ℕ, 1950 = p + q * OMA.S_oeis_a219052.c 1950 ∧ 2 * q ≤ 1950 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1951 : ∃ p q : ℕ, 1951 = p + q * OMA.S_oeis_a219052.c 1951 ∧ 2 * q ≤ 1951 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨17, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 : ∃ p q : ℕ, 1952 = p + q * OMA.S_oeis_a219052.c 1952 ∧ 2 * q ≤ 1952 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1953 : ∃ p q : ℕ, 1953 = p + q * OMA.S_oeis_a219052.c 1953 ∧ 2 * q ≤ 1953 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨359, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 : ∃ p q : ℕ, 1954 = p + q * OMA.S_oeis_a219052.c 1954 ∧ 2 * q ≤ 1954 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1955 : ∃ p q : ℕ, 1955 = p + q * OMA.S_oeis_a219052.c 1955 ∧ 2 * q ≤ 1955 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 : ∃ p q : ℕ, 1956 = p + q * OMA.S_oeis_a219052.c 1956 ∧ 2 * q ≤ 1956 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1009, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1957 : ∃ p q : ℕ, 1957 = p + q * OMA.S_oeis_a219052.c 1957 ∧ 2 * q ≤ 1957 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨443, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 : ∃ p q : ℕ, 1958 = p + q * OMA.S_oeis_a219052.c 1958 ∧ 2 * q ≤ 1958 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1039, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1959 : ∃ p q : ℕ, 1959 = p + q * OMA.S_oeis_a219052.c 1959 ∧ 2 * q ≤ 1959 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 : ∃ p q : ℕ, 1960 = p + q * OMA.S_oeis_a219052.c 1960 ∧ 2 * q ≤ 1960 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1961 : ∃ p q : ℕ, 1961 = p + q * OMA.S_oeis_a219052.c 1961 ∧ 2 * q ≤ 1961 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨283, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 : ∃ p q : ℕ, 1962 = p + q * OMA.S_oeis_a219052.c 1962 ∧ 2 * q ≤ 1962 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨991, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1963 : ∃ p q : ℕ, 1963 = p + q * OMA.S_oeis_a219052.c 1963 ∧ 2 * q ≤ 1963 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 751, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 : ∃ p q : ℕ, 1964 = p + q * OMA.S_oeis_a219052.c 1964 ∧ 2 * q ≤ 1964 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1237, 727, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1965 : ∃ p q : ℕ, 1965 = p + q * OMA.S_oeis_a219052.c 1965 ∧ 2 * q ≤ 1965 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 : ∃ p q : ℕ, 1966 = p + q * OMA.S_oeis_a219052.c 1966 ∧ 2 * q ≤ 1966 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1013, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1967 : ∃ p q : ℕ, 1967 = p + q * OMA.S_oeis_a219052.c 1967 ∧ 2 * q ≤ 1967 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 : ∃ p q : ℕ, 1968 = p + q * OMA.S_oeis_a219052.c 1968 ∧ 2 * q ≤ 1968 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨991, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1969 : ∃ p q : ℕ, 1969 = p + q * OMA.S_oeis_a219052.c 1969 ∧ 2 * q ≤ 1969 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 : ∃ p q : ℕ, 1970 = p + q * OMA.S_oeis_a219052.c 1970 ∧ 2 * q ≤ 1970 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1033, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1971 : ∃ p q : ℕ, 1971 = p + q * OMA.S_oeis_a219052.c 1971 ∧ 2 * q ≤ 1971 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨397, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1972 : ∃ p q : ℕ, 1972 = p + q * OMA.S_oeis_a219052.c 1972 ∧ 2 * q ≤ 1972 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1061, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1973 : ∃ p q : ℕ, 1973 = p + q * OMA.S_oeis_a219052.c 1973 ∧ 2 * q ≤ 1973 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨211, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1974 : ∃ p q : ℕ, 1974 = p + q * OMA.S_oeis_a219052.c 1974 ∧ 2 * q ≤ 1974 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨991, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1975 : ∃ p q : ℕ, 1975 = p + q * OMA.S_oeis_a219052.c 1975 ∧ 2 * q ≤ 1975 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨353, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1976 : ∃ p q : ℕ, 1976 = p + q * OMA.S_oeis_a219052.c 1976 ∧ 2 * q ≤ 1976 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1237, 739, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1977 : ∃ p q : ℕ, 1977 = p + q * OMA.S_oeis_a219052.c 1977 ∧ 2 * q ≤ 1977 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨383, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1978 : ∃ p q : ℕ, 1978 = p + q * OMA.S_oeis_a219052.c 1978 ∧ 2 * q ≤ 1978 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1979 : ∃ p q : ℕ, 1979 = p + q * OMA.S_oeis_a219052.c 1979 ∧ 2 * q ≤ 1979 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1980 : ∃ p q : ℕ, 1980 = p + q * OMA.S_oeis_a219052.c 1980 ∧ 2 * q ≤ 1980 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1009, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1981 : ∃ p q : ℕ, 1981 = p + q * OMA.S_oeis_a219052.c 1981 ∧ 2 * q ≤ 1981 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨443, 769, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1982 : ∃ p q : ℕ, 1982 = p + q * OMA.S_oeis_a219052.c 1982 ∧ 2 * q ≤ 1982 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1129, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1983 : ∃ p q : ℕ, 1983 = p + q * OMA.S_oeis_a219052.c 1983 ∧ 2 * q ≤ 1983 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1984 : ∃ p q : ℕ, 1984 = p + q * OMA.S_oeis_a219052.c 1984 ∧ 2 * q ≤ 1984 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1985 : ∃ p q : ℕ, 1985 = p + q * OMA.S_oeis_a219052.c 1985 ∧ 2 * q ≤ 1985 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1986 : ∃ p q : ℕ, 1986 = p + q * OMA.S_oeis_a219052.c 1986 ∧ 2 * q ≤ 1986 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1987 : ∃ p q : ℕ, 1987 = p + q * OMA.S_oeis_a219052.c 1987 ∧ 2 * q ≤ 1987 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨113, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1988 : ∃ p q : ℕ, 1988 = p + q * OMA.S_oeis_a219052.c 1988 ∧ 2 * q ≤ 1988 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1021, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1989 : ∃ p q : ℕ, 1989 = p + q * OMA.S_oeis_a219052.c 1989 ∧ 2 * q ≤ 1989 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨443, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1990 : ∃ p q : ℕ, 1990 = p + q * OMA.S_oeis_a219052.c 1990 ∧ 2 * q ≤ 1990 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1013, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1991 : ∃ p q : ℕ, 1991 = p + q * OMA.S_oeis_a219052.c 1991 ∧ 2 * q ≤ 1991 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1992 : ∃ p q : ℕ, 1992 = p + q * OMA.S_oeis_a219052.c 1992 ∧ 2 * q ≤ 1992 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1993 : ∃ p q : ℕ, 1993 = p + q * OMA.S_oeis_a219052.c 1993 ∧ 2 * q ≤ 1993 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨491, 751, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1994 : ∃ p q : ℕ, 1994 = p + q * OMA.S_oeis_a219052.c 1994 ∧ 2 * q ≤ 1994 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1171, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1995 : ∃ p q : ℕ, 1995 = p + q * OMA.S_oeis_a219052.c 1995 ∧ 2 * q ≤ 1995 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨401, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1996 : ∃ p q : ℕ, 1996 = p + q * OMA.S_oeis_a219052.c 1996 ∧ 2 * q ≤ 1996 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1997 : ∃ p q : ℕ, 1997 = p + q * OMA.S_oeis_a219052.c 1997 ∧ 2 * q ≤ 1997 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1998 : ∃ p q : ℕ, 1998 = p + q * OMA.S_oeis_a219052.c 1998 ∧ 2 * q ≤ 1998 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1031, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1999 : ∃ p q : ℕ, 1999 = p + q * OMA.S_oeis_a219052.c 1999 ∧ 2 * q ≤ 1999 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨281, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2000 : ∃ p q : ℕ, 2000 = p + q * OMA.S_oeis_a219052.c 2000 ∧ 2 * q ≤ 2000 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2001 : ∃ p q : ℕ, 2001 = p + q * OMA.S_oeis_a219052.c 2001 ∧ 2 * q ≤ 2001 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 : ∃ p q : ℕ, 2002 = p + q * OMA.S_oeis_a219052.c 2002 ∧ 2 * q ≤ 2002 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1061, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 : ∃ p q : ℕ, 2003 = p + q * OMA.S_oeis_a219052.c 2003 ∧ 2 * q ≤ 2003 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨349, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 : ∃ p q : ℕ, 2004 = p + q * OMA.S_oeis_a219052.c 2004 ∧ 2 * q ≤ 2004 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1021, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 : ∃ p q : ℕ, 2005 = p + q * OMA.S_oeis_a219052.c 2005 ∧ 2 * q ≤ 2005 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨383, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ p q : ℕ, 2006 = p + q * OMA.S_oeis_a219052.c 2006 ∧ 2 * q ≤ 2006 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1039, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ p q : ℕ, 2007 = p + q * OMA.S_oeis_a219052.c 2007 ∧ 2 * q ≤ 2007 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ p q : ℕ, 2008 = p + q * OMA.S_oeis_a219052.c 2008 ∧ 2 * q ≤ 2008 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1031, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ p q : ℕ, 2009 = p + q * OMA.S_oeis_a219052.c 2009 ∧ 2 * q ≤ 2009 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ p q : ℕ, 2010 = p + q * OMA.S_oeis_a219052.c 2010 ∧ 2 * q ≤ 2010 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ p q : ℕ, 2011 = p + q * OMA.S_oeis_a219052.c 2011 ∧ 2 * q ≤ 2011 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ p q : ℕ, 2012 = p + q * OMA.S_oeis_a219052.c 2012 ∧ 2 * q ≤ 2012 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1129, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ p q : ℕ, 2013 = p + q * OMA.S_oeis_a219052.c 2013 ∧ 2 * q ≤ 2013 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ p q : ℕ, 2014 = p + q * OMA.S_oeis_a219052.c 2014 ∧ 2 * q ≤ 2014 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1031, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ p q : ℕ, 2015 = p + q * OMA.S_oeis_a219052.c 2015 ∧ 2 * q ≤ 2015 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨733, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ p q : ℕ, 2016 = p + q * OMA.S_oeis_a219052.c 2016 ∧ 2 * q ≤ 2016 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ p q : ℕ, 2017 = p + q * OMA.S_oeis_a219052.c 2017 ∧ 2 * q ≤ 2017 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨359, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ p q : ℕ, 2018 = p + q * OMA.S_oeis_a219052.c 2018 ∧ 2 * q ≤ 2018 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1009, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ p q : ℕ, 2019 = p + q * OMA.S_oeis_a219052.c 2019 ∧ 2 * q ≤ 2019 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ p q : ℕ, 2020 = p + q * OMA.S_oeis_a219052.c 2020 ∧ 2 * q ≤ 2020 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1193, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ p q : ℕ, 2021 = p + q * OMA.S_oeis_a219052.c 2021 ∧ 2 * q ≤ 2021 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ p q : ℕ, 2022 = p + q * OMA.S_oeis_a219052.c 2022 ∧ 2 * q ≤ 2022 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1013, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ p q : ℕ, 2023 = p + q * OMA.S_oeis_a219052.c 2023 ∧ 2 * q ≤ 2023 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ p q : ℕ, 2024 = p + q * OMA.S_oeis_a219052.c 2024 ∧ 2 * q ≤ 2024 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1087, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ p q : ℕ, 2025 = p + q * OMA.S_oeis_a219052.c 2025 ∧ 2 * q ≤ 2025 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ p q : ℕ, 2026 = p + q * OMA.S_oeis_a219052.c 2026 ∧ 2 * q ≤ 2026 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1283, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ p q : ℕ, 2027 = p + q * OMA.S_oeis_a219052.c 2027 ∧ 2 * q ≤ 2027 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ p q : ℕ, 2028 = p + q * OMA.S_oeis_a219052.c 2028 ∧ 2 * q ≤ 2028 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ p q : ℕ, 2029 = p + q * OMA.S_oeis_a219052.c 2029 ∧ 2 * q ≤ 2029 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨383, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ p q : ℕ, 2030 = p + q * OMA.S_oeis_a219052.c 2030 ∧ 2 * q ≤ 2030 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1039, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ p q : ℕ, 2031 = p + q * OMA.S_oeis_a219052.c 2031 ∧ 2 * q ≤ 2031 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ p q : ℕ, 2032 = p + q * OMA.S_oeis_a219052.c 2032 ∧ 2 * q ≤ 2032 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ p q : ℕ, 2033 = p + q * OMA.S_oeis_a219052.c 2033 ∧ 2 * q ≤ 2033 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨439, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ p q : ℕ, 2034 = p + q * OMA.S_oeis_a219052.c 2034 ∧ 2 * q ≤ 2034 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ p q : ℕ, 2035 = p + q * OMA.S_oeis_a219052.c 2035 ∧ 2 * q ≤ 2035 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ p q : ℕ, 2036 = p + q * OMA.S_oeis_a219052.c 2036 ∧ 2 * q ≤ 2036 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ p q : ℕ, 2037 = p + q * OMA.S_oeis_a219052.c 2037 ∧ 2 * q ≤ 2037 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ p q : ℕ, 2038 = p + q * OMA.S_oeis_a219052.c 2038 ∧ 2 * q ≤ 2038 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ p q : ℕ, 2039 = p + q * OMA.S_oeis_a219052.c 2039 ∧ 2 * q ≤ 2039 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ p q : ℕ, 2040 = p + q * OMA.S_oeis_a219052.c 2040 ∧ 2 * q ≤ 2040 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1021, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ p q : ℕ, 2041 = p + q * OMA.S_oeis_a219052.c 2041 ∧ 2 * q ≤ 2041 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ p q : ℕ, 2042 = p + q * OMA.S_oeis_a219052.c 2042 ∧ 2 * q ≤ 2042 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ p q : ℕ, 2043 = p + q * OMA.S_oeis_a219052.c 2043 ∧ 2 * q ≤ 2043 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ p q : ℕ, 2044 = p + q * OMA.S_oeis_a219052.c 2044 ∧ 2 * q ≤ 2044 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ p q : ℕ, 2045 = p + q * OMA.S_oeis_a219052.c 2045 ∧ 2 * q ≤ 2045 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ p q : ℕ, 2046 = p + q * OMA.S_oeis_a219052.c 2046 ∧ 2 * q ≤ 2046 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1033, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ p q : ℕ, 2047 = p + q * OMA.S_oeis_a219052.c 2047 ∧ 2 * q ≤ 2047 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ p q : ℕ, 2048 = p + q * OMA.S_oeis_a219052.c 2048 ∧ 2 * q ≤ 2048 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ p q : ℕ, 2049 = p + q * OMA.S_oeis_a219052.c 2049 ∧ 2 * q ≤ 2049 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ p q : ℕ, 2050 = p + q * OMA.S_oeis_a219052.c 2050 ∧ 2 * q ≤ 2050 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2051 : ∃ p q : ℕ, 2051 = p + q * OMA.S_oeis_a219052.c 2051 ∧ 2 * q ≤ 2051 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨337, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 : ∃ p q : ℕ, 2052 = p + q * OMA.S_oeis_a219052.c 2052 ∧ 2 * q ≤ 2052 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1033, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 : ∃ p q : ℕ, 2053 = p + q * OMA.S_oeis_a219052.c 2053 ∧ 2 * q ≤ 2053 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 : ∃ p q : ℕ, 2054 = p + q * OMA.S_oeis_a219052.c 2054 ∧ 2 * q ≤ 2054 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 : ∃ p q : ℕ, 2055 = p + q * OMA.S_oeis_a219052.c 2055 ∧ 2 * q ≤ 2055 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 : ∃ p q : ℕ, 2056 = p + q * OMA.S_oeis_a219052.c 2056 ∧ 2 * q ≤ 2056 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 : ∃ p q : ℕ, 2057 = p + q * OMA.S_oeis_a219052.c 2057 ∧ 2 * q ≤ 2057 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨439, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 : ∃ p q : ℕ, 2058 = p + q * OMA.S_oeis_a219052.c 2058 ∧ 2 * q ≤ 2058 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1229, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 : ∃ p q : ℕ, 2059 = p + q * OMA.S_oeis_a219052.c 2059 ∧ 2 * q ≤ 2059 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 : ∃ p q : ℕ, 2060 = p + q * OMA.S_oeis_a219052.c 2060 ∧ 2 * q ≤ 2060 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 : ∃ p q : ℕ, 2061 = p + q * OMA.S_oeis_a219052.c 2061 ∧ 2 * q ≤ 2061 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 : ∃ p q : ℕ, 2062 = p + q * OMA.S_oeis_a219052.c 2062 ∧ 2 * q ≤ 2062 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1091, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 : ∃ p q : ℕ, 2063 = p + q * OMA.S_oeis_a219052.c 2063 ∧ 2 * q ≤ 2063 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 : ∃ p q : ℕ, 2064 = p + q * OMA.S_oeis_a219052.c 2064 ∧ 2 * q ≤ 2064 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 : ∃ p q : ℕ, 2065 = p + q * OMA.S_oeis_a219052.c 2065 ∧ 2 * q ≤ 2065 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 : ∃ p q : ℕ, 2066 = p + q * OMA.S_oeis_a219052.c 2066 ∧ 2 * q ≤ 2066 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1237, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 : ∃ p q : ℕ, 2067 = p + q * OMA.S_oeis_a219052.c 2067 ∧ 2 * q ≤ 2067 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 : ∃ p q : ℕ, 2068 = p + q * OMA.S_oeis_a219052.c 2068 ∧ 2 * q ≤ 2068 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1259, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 : ∃ p q : ℕ, 2069 = p + q * OMA.S_oeis_a219052.c 2069 ∧ 2 * q ≤ 2069 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨211, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 : ∃ p q : ℕ, 2070 = p + q * OMA.S_oeis_a219052.c 2070 ∧ 2 * q ≤ 2070 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 : ∃ p q : ℕ, 2071 = p + q * OMA.S_oeis_a219052.c 2071 ∧ 2 * q ≤ 2071 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 : ∃ p q : ℕ, 2072 = p + q * OMA.S_oeis_a219052.c 2072 ∧ 2 * q ≤ 2072 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 : ∃ p q : ℕ, 2073 = p + q * OMA.S_oeis_a219052.c 2073 ∧ 2 * q ≤ 2073 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 : ∃ p q : ℕ, 2074 = p + q * OMA.S_oeis_a219052.c 2074 ∧ 2 * q ≤ 2074 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2075 : ∃ p q : ℕ, 2075 = p + q * OMA.S_oeis_a219052.c 2075 ∧ 2 * q ≤ 2075 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨193, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 : ∃ p q : ℕ, 2076 = p + q * OMA.S_oeis_a219052.c 2076 ∧ 2 * q ≤ 2076 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2077 : ∃ p q : ℕ, 2077 = p + q * OMA.S_oeis_a219052.c 2077 ∧ 2 * q ≤ 2077 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 : ∃ p q : ℕ, 2078 = p + q * OMA.S_oeis_a219052.c 2078 ∧ 2 * q ≤ 2078 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1039, 1039, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2079 : ∃ p q : ℕ, 2079 = p + q * OMA.S_oeis_a219052.c 2079 ∧ 2 * q ≤ 2079 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 : ∃ p q : ℕ, 2080 = p + q * OMA.S_oeis_a219052.c 2080 ∧ 2 * q ≤ 2080 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1049, 1031, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2081 : ∃ p q : ℕ, 2081 = p + q * OMA.S_oeis_a219052.c 2081 ∧ 2 * q ≤ 2081 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 : ∃ p q : ℕ, 2082 = p + q * OMA.S_oeis_a219052.c 2082 ∧ 2 * q ≤ 2082 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2083 : ∃ p q : ℕ, 2083 = p + q * OMA.S_oeis_a219052.c 2083 ∧ 2 * q ≤ 2083 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 : ∃ p q : ℕ, 2084 = p + q * OMA.S_oeis_a219052.c 2084 ∧ 2 * q ≤ 2084 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1087, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2085 : ∃ p q : ℕ, 2085 = p + q * OMA.S_oeis_a219052.c 2085 ∧ 2 * q ≤ 2085 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 : ∃ p q : ℕ, 2086 = p + q * OMA.S_oeis_a219052.c 2086 ∧ 2 * q ≤ 2086 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2087 : ∃ p q : ℕ, 2087 = p + q * OMA.S_oeis_a219052.c 2087 ∧ 2 * q ≤ 2087 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨193, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 : ∃ p q : ℕ, 2088 = p + q * OMA.S_oeis_a219052.c 2088 ∧ 2 * q ≤ 2088 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1049, 1039, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2089 : ∃ p q : ℕ, 2089 = p + q * OMA.S_oeis_a219052.c 2089 ∧ 2 * q ≤ 2089 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨251, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 : ∃ p q : ℕ, 2090 = p + q * OMA.S_oeis_a219052.c 2090 ∧ 2 * q ≤ 2090 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 1021, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2091 : ∃ p q : ℕ, 2091 = p + q * OMA.S_oeis_a219052.c 2091 ∧ 2 * q ≤ 2091 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 : ∃ p q : ℕ, 2092 = p + q * OMA.S_oeis_a219052.c 2092 ∧ 2 * q ≤ 2092 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2093 : ∃ p q : ℕ, 2093 = p + q * OMA.S_oeis_a219052.c 2093 ∧ 2 * q ≤ 2093 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 : ∃ p q : ℕ, 2094 = p + q * OMA.S_oeis_a219052.c 2094 ∧ 2 * q ≤ 2094 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2095 : ∃ p q : ℕ, 2095 = p + q * OMA.S_oeis_a219052.c 2095 ∧ 2 * q ≤ 2095 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 : ∃ p q : ℕ, 2096 = p + q * OMA.S_oeis_a219052.c 2096 ∧ 2 * q ≤ 2096 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1213, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2097 : ∃ p q : ℕ, 2097 = p + q * OMA.S_oeis_a219052.c 2097 ∧ 2 * q ≤ 2097 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨439, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 : ∃ p q : ℕ, 2098 = p + q * OMA.S_oeis_a219052.c 2098 ∧ 2 * q ≤ 2098 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1451, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2099 : ∃ p q : ℕ, 2099 = p + q * OMA.S_oeis_a219052.c 2099 ∧ 2 * q ≤ 2099 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 : ∃ p q : ℕ, 2100 = p + q * OMA.S_oeis_a219052.c 2100 ∧ 2 * q ≤ 2100 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 1049, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2101 : ∃ p q : ℕ, 2101 = p + q * OMA.S_oeis_a219052.c 2101 ∧ 2 * q ≤ 2101 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨443, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 : ∃ p q : ℕ, 2102 = p + q * OMA.S_oeis_a219052.c 2102 ∧ 2 * q ≤ 2102 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2103 : ∃ p q : ℕ, 2103 = p + q * OMA.S_oeis_a219052.c 2103 ∧ 2 * q ≤ 2103 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨397, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 : ∃ p q : ℕ, 2104 = p + q * OMA.S_oeis_a219052.c 2104 ∧ 2 * q ≤ 2104 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1193, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2105 : ∃ p q : ℕ, 2105 = p + q * OMA.S_oeis_a219052.c 2105 ∧ 2 * q ≤ 2105 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 : ∃ p q : ℕ, 2106 = p + q * OMA.S_oeis_a219052.c 2106 ∧ 2 * q ≤ 2106 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2107 : ∃ p q : ℕ, 2107 = p + q * OMA.S_oeis_a219052.c 2107 ∧ 2 * q ≤ 2107 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨401, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 : ∃ p q : ℕ, 2108 = p + q * OMA.S_oeis_a219052.c 2108 ∧ 2 * q ≤ 2108 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 1039, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2109 : ∃ p q : ℕ, 2109 = p + q * OMA.S_oeis_a219052.c 2109 ∧ 2 * q ≤ 2109 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨227, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 : ∃ p q : ℕ, 2110 = p + q * OMA.S_oeis_a219052.c 2110 ∧ 2 * q ≤ 2110 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1229, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2111 : ∃ p q : ℕ, 2111 = p + q * OMA.S_oeis_a219052.c 2111 ∧ 2 * q ≤ 2111 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 : ∃ p q : ℕ, 2112 = p + q * OMA.S_oeis_a219052.c 2112 ∧ 2 * q ≤ 2112 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1171, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2113 : ∃ p q : ℕ, 2113 = p + q * OMA.S_oeis_a219052.c 2113 ∧ 2 * q ≤ 2113 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨599, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 : ∃ p q : ℕ, 2114 = p + q * OMA.S_oeis_a219052.c 2114 ∧ 2 * q ≤ 2114 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2115 : ∃ p q : ℕ, 2115 = p + q * OMA.S_oeis_a219052.c 2115 ∧ 2 * q ≤ 2115 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 : ∃ p q : ℕ, 2116 = p + q * OMA.S_oeis_a219052.c 2116 ∧ 2 * q ≤ 2116 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2117 : ∃ p q : ℕ, 2117 = p + q * OMA.S_oeis_a219052.c 2117 ∧ 2 * q ≤ 2117 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨919, 599, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 : ∃ p q : ℕ, 2118 = p + q * OMA.S_oeis_a219052.c 2118 ∧ 2 * q ≤ 2118 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 1049, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2119 : ∃ p q : ℕ, 2119 = p + q * OMA.S_oeis_a219052.c 2119 ∧ 2 * q ≤ 2119 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 : ∃ p q : ℕ, 2120 = p + q * OMA.S_oeis_a219052.c 2120 ∧ 2 * q ≤ 2120 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1129, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2121 : ∃ p q : ℕ, 2121 = p + q * OMA.S_oeis_a219052.c 2121 ∧ 2 * q ≤ 2121 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨443, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 : ∃ p q : ℕ, 2122 = p + q * OMA.S_oeis_a219052.c 2122 ∧ 2 * q ≤ 2122 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2123 : ∃ p q : ℕ, 2123 = p + q * OMA.S_oeis_a219052.c 2123 ∧ 2 * q ≤ 2123 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨757, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 : ∃ p q : ℕ, 2124 = p + q * OMA.S_oeis_a219052.c 2124 ∧ 2 * q ≤ 2124 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 1031, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2125 : ∃ p q : ℕ, 2125 = p + q * OMA.S_oeis_a219052.c 2125 ∧ 2 * q ≤ 2125 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨467, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 : ∃ p q : ℕ, 2126 = p + q * OMA.S_oeis_a219052.c 2126 ∧ 2 * q ≤ 2126 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 1063, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2127 : ∃ p q : ℕ, 2127 = p + q * OMA.S_oeis_a219052.c 2127 ∧ 2 * q ≤ 2127 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 : ∃ p q : ℕ, 2128 = p + q * OMA.S_oeis_a219052.c 2128 ∧ 2 * q ≤ 2128 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2129 : ∃ p q : ℕ, 2129 = p + q * OMA.S_oeis_a219052.c 2129 ∧ 2 * q ≤ 2129 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 : ∃ p q : ℕ, 2130 = p + q * OMA.S_oeis_a219052.c 2130 ∧ 2 * q ≤ 2130 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 1061, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2131 : ∃ p q : ℕ, 2131 = p + q * OMA.S_oeis_a219052.c 2131 ∧ 2 * q ≤ 2131 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 : ∃ p q : ℕ, 2132 = p + q * OMA.S_oeis_a219052.c 2132 ∧ 2 * q ≤ 2132 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 1063, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2133 : ∃ p q : ℕ, 2133 = p + q * OMA.S_oeis_a219052.c 2133 ∧ 2 * q ≤ 2133 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨239, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 : ∃ p q : ℕ, 2134 = p + q * OMA.S_oeis_a219052.c 2134 ∧ 2 * q ≤ 2134 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 1031, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2135 : ∃ p q : ℕ, 2135 = p + q * OMA.S_oeis_a219052.c 2135 ∧ 2 * q ≤ 2135 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 : ∃ p q : ℕ, 2136 = p + q * OMA.S_oeis_a219052.c 2136 ∧ 2 * q ≤ 2136 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1249, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2137 : ∃ p q : ℕ, 2137 = p + q * OMA.S_oeis_a219052.c 2137 ∧ 2 * q ≤ 2137 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 : ∃ p q : ℕ, 2138 = p + q * OMA.S_oeis_a219052.c 2138 ∧ 2 * q ≤ 2138 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1087, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2139 : ∃ p q : ℕ, 2139 = p + q * OMA.S_oeis_a219052.c 2139 ∧ 2 * q ≤ 2139 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 : ∃ p q : ℕ, 2140 = p + q * OMA.S_oeis_a219052.c 2140 ∧ 2 * q ≤ 2140 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1259, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2141 : ∃ p q : ℕ, 2141 = p + q * OMA.S_oeis_a219052.c 2141 ∧ 2 * q ≤ 2141 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 : ∃ p q : ℕ, 2142 = p + q * OMA.S_oeis_a219052.c 2142 ∧ 2 * q ≤ 2142 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2143 : ∃ p q : ℕ, 2143 = p + q * OMA.S_oeis_a219052.c 2143 ∧ 2 * q ≤ 2143 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨521, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 : ∃ p q : ℕ, 2144 = p + q * OMA.S_oeis_a219052.c 2144 ∧ 2 * q ≤ 2144 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2145 : ∃ p q : ℕ, 2145 = p + q * OMA.S_oeis_a219052.c 2145 ∧ 2 * q ≤ 2145 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 : ∃ p q : ℕ, 2146 = p + q * OMA.S_oeis_a219052.c 2146 ∧ 2 * q ≤ 2146 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1259, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2147 : ∃ p q : ℕ, 2147 = p + q * OMA.S_oeis_a219052.c 2147 ∧ 2 * q ≤ 2147 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨601, 773, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 : ∃ p q : ℕ, 2148 = p + q * OMA.S_oeis_a219052.c 2148 ∧ 2 * q ≤ 2148 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1087, 1061, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2149 : ∃ p q : ℕ, 2149 = p + q * OMA.S_oeis_a219052.c 2149 ∧ 2 * q ≤ 2149 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 : ∃ p q : ℕ, 2150 = p + q * OMA.S_oeis_a219052.c 2150 ∧ 2 * q ≤ 2150 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1087, 1063, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2151 : ∃ p q : ℕ, 2151 = p + q * OMA.S_oeis_a219052.c 2151 ∧ 2 * q ≤ 2151 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2152 : ∃ p q : ℕ, 2152 = p + q * OMA.S_oeis_a219052.c 2152 ∧ 2 * q ≤ 2152 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 1049, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2153 : ∃ p q : ℕ, 2153 = p + q * OMA.S_oeis_a219052.c 2153 ∧ 2 * q ≤ 2153 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 : ∃ p q : ℕ, 2154 = p + q * OMA.S_oeis_a219052.c 2154 ∧ 2 * q ≤ 2154 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1201, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2155 : ∃ p q : ℕ, 2155 = p + q * OMA.S_oeis_a219052.c 2155 ∧ 2 * q ≤ 2155 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2156 : ∃ p q : ℕ, 2156 = p + q * OMA.S_oeis_a219052.c 2156 ∧ 2 * q ≤ 2156 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 1063, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2157 : ∃ p q : ℕ, 2157 = p + q * OMA.S_oeis_a219052.c 2157 ∧ 2 * q ≤ 2157 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2158 : ∃ p q : ℕ, 2158 = p + q * OMA.S_oeis_a219052.c 2158 ∧ 2 * q ≤ 2158 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1109, 1049, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2159 : ∃ p q : ℕ, 2159 = p + q * OMA.S_oeis_a219052.c 2159 ∧ 2 * q ≤ 2159 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 863, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2160 : ∃ p q : ℕ, 2160 = p + q * OMA.S_oeis_a219052.c 2160 ∧ 2 * q ≤ 2160 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1091, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2161 : ∃ p q : ℕ, 2161 = p + q * OMA.S_oeis_a219052.c 2161 ∧ 2 * q ≤ 2161 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 : ∃ p q : ℕ, 2162 = p + q * OMA.S_oeis_a219052.c 2162 ∧ 2 * q ≤ 2162 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1303, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2163 : ∃ p q : ℕ, 2163 = p + q * OMA.S_oeis_a219052.c 2163 ∧ 2 * q ≤ 2163 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2164 : ∃ p q : ℕ, 2164 = p + q * OMA.S_oeis_a219052.c 2164 ∧ 2 * q ≤ 2164 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2165 : ∃ p q : ℕ, 2165 = p + q * OMA.S_oeis_a219052.c 2165 ∧ 2 * q ≤ 2165 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨307, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2166 : ∃ p q : ℕ, 2166 = p + q * OMA.S_oeis_a219052.c 2166 ∧ 2 * q ≤ 2166 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 1049, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2167 : ∃ p q : ℕ, 2167 = p + q * OMA.S_oeis_a219052.c 2167 ∧ 2 * q ≤ 2167 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2168 : ∃ p q : ℕ, 2168 = p + q * OMA.S_oeis_a219052.c 2168 ∧ 2 * q ≤ 2168 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2169 : ∃ p q : ℕ, 2169 = p + q * OMA.S_oeis_a219052.c 2169 ∧ 2 * q ≤ 2169 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2170 : ∃ p q : ℕ, 2170 = p + q * OMA.S_oeis_a219052.c 2170 ∧ 2 * q ≤ 2170 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2171 : ∃ p q : ℕ, 2171 = p + q * OMA.S_oeis_a219052.c 2171 ∧ 2 * q ≤ 2171 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨577, 797, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2172 : ∃ p q : ℕ, 2172 = p + q * OMA.S_oeis_a219052.c 2172 ∧ 2 * q ≤ 2172 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2173 : ∃ p q : ℕ, 2173 = p + q * OMA.S_oeis_a219052.c 2173 ∧ 2 * q ≤ 2173 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2174 : ∃ p q : ℕ, 2174 = p + q * OMA.S_oeis_a219052.c 2174 ∧ 2 * q ≤ 2174 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 1021, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2175 : ∃ p q : ℕ, 2175 = p + q * OMA.S_oeis_a219052.c 2175 ∧ 2 * q ≤ 2175 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 863, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2176 : ∃ p q : ℕ, 2176 = p + q * OMA.S_oeis_a219052.c 2176 ∧ 2 * q ≤ 2176 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1163, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2177 : ∃ p q : ℕ, 2177 = p + q * OMA.S_oeis_a219052.c 2177 ∧ 2 * q ≤ 2177 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨499, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2178 : ∃ p q : ℕ, 2178 = p + q * OMA.S_oeis_a219052.c 2178 ∧ 2 * q ≤ 2178 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1091, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2179 : ∃ p q : ℕ, 2179 = p + q * OMA.S_oeis_a219052.c 2179 ∧ 2 * q ≤ 2179 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 : ∃ p q : ℕ, 2180 = p + q * OMA.S_oeis_a219052.c 2180 ∧ 2 * q ≤ 2180 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1129, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2181 : ∃ p q : ℕ, 2181 = p + q * OMA.S_oeis_a219052.c 2181 ∧ 2 * q ≤ 2181 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2182 : ∃ p q : ℕ, 2182 = p + q * OMA.S_oeis_a219052.c 2182 ∧ 2 * q ≤ 2182 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1361, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2183 : ∃ p q : ℕ, 2183 = p + q * OMA.S_oeis_a219052.c 2183 ∧ 2 * q ≤ 2183 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨241, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2184 : ∃ p q : ℕ, 2184 = p + q * OMA.S_oeis_a219052.c 2184 ∧ 2 * q ≤ 2184 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2185 : ∃ p q : ℕ, 2185 = p + q * OMA.S_oeis_a219052.c 2185 ∧ 2 * q ≤ 2185 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2186 : ∃ p q : ℕ, 2186 = p + q * OMA.S_oeis_a219052.c 2186 ∧ 2 * q ≤ 2186 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 1093, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2187 : ∃ p q : ℕ, 2187 = p + q * OMA.S_oeis_a219052.c 2187 ∧ 2 * q ≤ 2187 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2188 : ∃ p q : ℕ, 2188 = p + q * OMA.S_oeis_a219052.c 2188 ∧ 2 * q ≤ 2188 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2189 : ∃ p q : ℕ, 2189 = p + q * OMA.S_oeis_a219052.c 2189 ∧ 2 * q ≤ 2189 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2190 : ∃ p q : ℕ, 2190 = p + q * OMA.S_oeis_a219052.c 2190 ∧ 2 * q ≤ 2190 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1097, 1093, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2191 : ∃ p q : ℕ, 2191 = p + q * OMA.S_oeis_a219052.c 2191 ∧ 2 * q ≤ 2191 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2192 : ∃ p q : ℕ, 2192 = p + q * OMA.S_oeis_a219052.c 2192 ∧ 2 * q ≤ 2192 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2193 : ∃ p q : ℕ, 2193 = p + q * OMA.S_oeis_a219052.c 2193 ∧ 2 * q ≤ 2193 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨547, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2194 : ∃ p q : ℕ, 2194 = p + q * OMA.S_oeis_a219052.c 2194 ∧ 2 * q ≤ 2194 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1283, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2195 : ∃ p q : ℕ, 2195 = p + q * OMA.S_oeis_a219052.c 2195 ∧ 2 * q ≤ 2195 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2196 : ∃ p q : ℕ, 2196 = p + q * OMA.S_oeis_a219052.c 2196 ∧ 2 * q ≤ 2196 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 1093, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2197 : ∃ p q : ℕ, 2197 = p + q * OMA.S_oeis_a219052.c 2197 ∧ 2 * q ≤ 2197 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨479, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2198 : ∃ p q : ℕ, 2198 = p + q * OMA.S_oeis_a219052.c 2198 ∧ 2 * q ≤ 2198 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1201, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2199 : ∃ p q : ℕ, 2199 = p + q * OMA.S_oeis_a219052.c 2199 ∧ 2 * q ≤ 2199 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨541, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2200 : ∃ p q : ℕ, 2200 = p + q * OMA.S_oeis_a219052.c 2200 ∧ 2 * q ≤ 2200 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 1097, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2201 : ∃ p q : ℕ, 2201 = p + q * OMA.S_oeis_a219052.c 2201 ∧ 2 * q ≤ 2201 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2202 : ∃ p q : ℕ, 2202 = p + q * OMA.S_oeis_a219052.c 2202 ∧ 2 * q ≤ 2202 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 1049, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2203 : ∃ p q : ℕ, 2203 = p + q * OMA.S_oeis_a219052.c 2203 ∧ 2 * q ≤ 2203 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨137, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2204 : ∃ p q : ℕ, 2204 = p + q * OMA.S_oeis_a219052.c 2204 ∧ 2 * q ≤ 2204 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2205 : ∃ p q : ℕ, 2205 = p + q * OMA.S_oeis_a219052.c 2205 ∧ 2 * q ≤ 2205 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨443, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2206 : ∃ p q : ℕ, 2206 = p + q * OMA.S_oeis_a219052.c 2206 ∧ 2 * q ≤ 2206 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2207 : ∃ p q : ℕ, 2207 = p + q * OMA.S_oeis_a219052.c 2207 ∧ 2 * q ≤ 2207 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨769, 719, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2208 : ∃ p q : ℕ, 2208 = p + q * OMA.S_oeis_a219052.c 2208 ∧ 2 * q ≤ 2208 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2209 : ∃ p q : ℕ, 2209 = p + q * OMA.S_oeis_a219052.c 2209 ∧ 2 * q ≤ 2209 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨563, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2210 : ∃ p q : ℕ, 2210 = p + q * OMA.S_oeis_a219052.c 2210 ∧ 2 * q ≤ 2210 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1291, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2211 : ∃ p q : ℕ, 2211 = p + q * OMA.S_oeis_a219052.c 2211 ∧ 2 * q ≤ 2211 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2212 : ∃ p q : ℕ, 2212 = p + q * OMA.S_oeis_a219052.c 2212 ∧ 2 * q ≤ 2212 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1259, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2213 : ∃ p q : ℕ, 2213 = p + q * OMA.S_oeis_a219052.c 2213 ∧ 2 * q ≤ 2213 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨499, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2214 : ∃ p q : ℕ, 2214 = p + q * OMA.S_oeis_a219052.c 2214 ∧ 2 * q ≤ 2214 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 1061, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2215 : ∃ p q : ℕ, 2215 = p + q * OMA.S_oeis_a219052.c 2215 ∧ 2 * q ≤ 2215 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2216 : ∃ p q : ℕ, 2216 = p + q * OMA.S_oeis_a219052.c 2216 ∧ 2 * q ≤ 2216 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1279, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2217 : ∃ p q : ℕ, 2217 = p + q * OMA.S_oeis_a219052.c 2217 ∧ 2 * q ≤ 2217 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2218 : ∃ p q : ℕ, 2218 = p + q * OMA.S_oeis_a219052.c 2218 ∧ 2 * q ≤ 2218 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1109, 1109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2219 : ∃ p q : ℕ, 2219 = p + q * OMA.S_oeis_a219052.c 2219 ∧ 2 * q ≤ 2219 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨541, 839, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2220 : ∃ p q : ℕ, 2220 = p + q * OMA.S_oeis_a219052.c 2220 ∧ 2 * q ≤ 2220 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 1097, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2221 : ∃ p q : ℕ, 2221 = p + q * OMA.S_oeis_a219052.c 2221 ∧ 2 * q ≤ 2221 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2222 : ∃ p q : ℕ, 2222 = p + q * OMA.S_oeis_a219052.c 2222 ∧ 2 * q ≤ 2222 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1129, 1093, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2223 : ∃ p q : ℕ, 2223 = p + q * OMA.S_oeis_a219052.c 2223 ∧ 2 * q ≤ 2223 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2224 : ∃ p q : ℕ, 2224 = p + q * OMA.S_oeis_a219052.c 2224 ∧ 2 * q ≤ 2224 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1277, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2225 : ∃ p q : ℕ, 2225 = p + q * OMA.S_oeis_a219052.c 2225 ∧ 2 * q ≤ 2225 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2226 : ∃ p q : ℕ, 2226 = p + q * OMA.S_oeis_a219052.c 2226 ∧ 2 * q ≤ 2226 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1163, 1063, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2227 : ∃ p q : ℕ, 2227 = p + q * OMA.S_oeis_a219052.c 2227 ∧ 2 * q ≤ 2227 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2228 : ∃ p q : ℕ, 2228 = p + q * OMA.S_oeis_a219052.c 2228 ∧ 2 * q ≤ 2228 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1237, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2229 : ∃ p q : ℕ, 2229 = p + q * OMA.S_oeis_a219052.c 2229 ∧ 2 * q ≤ 2229 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨467, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2230 : ∃ p q : ℕ, 2230 = p + q * OMA.S_oeis_a219052.c 2230 ∧ 2 * q ≤ 2230 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1319, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2231 : ∃ p q : ℕ, 2231 = p + q * OMA.S_oeis_a219052.c 2231 ∧ 2 * q ≤ 2231 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2232 : ∃ p q : ℕ, 2232 = p + q * OMA.S_oeis_a219052.c 2232 ∧ 2 * q ≤ 2232 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 1109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2233 : ∃ p q : ℕ, 2233 = p + q * OMA.S_oeis_a219052.c 2233 ∧ 2 * q ≤ 2233 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨587, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2234 : ∃ p q : ℕ, 2234 = p + q * OMA.S_oeis_a219052.c 2234 ∧ 2 * q ≤ 2234 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1213, 1021, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2235 : ∃ p q : ℕ, 2235 = p + q * OMA.S_oeis_a219052.c 2235 ∧ 2 * q ≤ 2235 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨613, 811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2236 : ∃ p q : ℕ, 2236 = p + q * OMA.S_oeis_a219052.c 2236 ∧ 2 * q ≤ 2236 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1373, 863, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2237 : ∃ p q : ℕ, 2237 = p + q * OMA.S_oeis_a219052.c 2237 ∧ 2 * q ≤ 2237 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨523, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 : ∃ p q : ℕ, 2238 = p + q * OMA.S_oeis_a219052.c 2238 ∧ 2 * q ≤ 2238 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 1021, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2239 : ∃ p q : ℕ, 2239 = p + q * OMA.S_oeis_a219052.c 2239 ∧ 2 * q ≤ 2239 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨521, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 : ∃ p q : ℕ, 2240 = p + q * OMA.S_oeis_a219052.c 2240 ∧ 2 * q ≤ 2240 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1201, 1039, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2241 : ∃ p q : ℕ, 2241 = p + q * OMA.S_oeis_a219052.c 2241 ∧ 2 * q ≤ 2241 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2242 : ∃ p q : ℕ, 2242 = p + q * OMA.S_oeis_a219052.c 2242 ∧ 2 * q ≤ 2242 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 1091, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2243 : ∃ p q : ℕ, 2243 = p + q * OMA.S_oeis_a219052.c 2243 ∧ 2 * q ≤ 2243 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 : ∃ p q : ℕ, 2244 = p + q * OMA.S_oeis_a219052.c 2244 ∧ 2 * q ≤ 2244 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1223, 1021, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2245 : ∃ p q : ℕ, 2245 = p + q * OMA.S_oeis_a219052.c 2245 ∧ 2 * q ≤ 2245 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2246 : ∃ p q : ℕ, 2246 = p + q * OMA.S_oeis_a219052.c 2246 ∧ 2 * q ≤ 2246 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 1123, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2247 : ∃ p q : ℕ, 2247 = p + q * OMA.S_oeis_a219052.c 2247 ∧ 2 * q ≤ 2247 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2248 : ∃ p q : ℕ, 2248 = p + q * OMA.S_oeis_a219052.c 2248 ∧ 2 * q ≤ 2248 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 1061, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2249 : ∃ p q : ℕ, 2249 = p + q * OMA.S_oeis_a219052.c 2249 ∧ 2 * q ≤ 2249 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨487, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2250 : ∃ p q : ℕ, 2250 = p + q * OMA.S_oeis_a219052.c 2250 ∧ 2 * q ≤ 2250 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2251 : ∃ p q : ℕ, 2251 = p + q * OMA.S_oeis_a219052.c 2251 ∧ 2 * q ≤ 2251 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨269, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 : ∃ p q : ℕ, 2252 = p + q * OMA.S_oeis_a219052.c 2252 ∧ 2 * q ≤ 2252 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1399, 853, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2253 : ∃ p q : ℕ, 2253 = p + q * OMA.S_oeis_a219052.c 2253 ∧ 2 * q ≤ 2253 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨439, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2254 : ∃ p q : ℕ, 2254 = p + q * OMA.S_oeis_a219052.c 2254 ∧ 2 * q ≤ 2254 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1163, 1091, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2255 : ∃ p q : ℕ, 2255 = p + q * OMA.S_oeis_a219052.c 2255 ∧ 2 * q ≤ 2255 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2256 : ∃ p q : ℕ, 2256 = p + q * OMA.S_oeis_a219052.c 2256 ∧ 2 * q ≤ 2256 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2257 : ∃ p q : ℕ, 2257 = p + q * OMA.S_oeis_a219052.c 2257 ∧ 2 * q ≤ 2257 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2258 : ∃ p q : ℕ, 2258 = p + q * OMA.S_oeis_a219052.c 2258 ∧ 2 * q ≤ 2258 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1657, 601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2259 : ∃ p q : ℕ, 2259 = p + q * OMA.S_oeis_a219052.c 2259 ∧ 2 * q ≤ 2259 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨293, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2260 : ∃ p q : ℕ, 2260 = p + q * OMA.S_oeis_a219052.c 2260 ∧ 2 * q ≤ 2260 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1319, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2261 : ∃ p q : ℕ, 2261 = p + q * OMA.S_oeis_a219052.c 2261 ∧ 2 * q ≤ 2261 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨499, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2262 : ∃ p q : ℕ, 2262 = p + q * OMA.S_oeis_a219052.c 2262 ∧ 2 * q ≤ 2262 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 1109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2263 : ∃ p q : ℕ, 2263 = p + q * OMA.S_oeis_a219052.c 2263 ∧ 2 * q ≤ 2263 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2264 : ∃ p q : ℕ, 2264 = p + q * OMA.S_oeis_a219052.c 2264 ∧ 2 * q ≤ 2264 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1327, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2265 : ∃ p q : ℕ, 2265 = p + q * OMA.S_oeis_a219052.c 2265 ∧ 2 * q ≤ 2265 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨547, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2266 : ∃ p q : ℕ, 2266 = p + q * OMA.S_oeis_a219052.c 2266 ∧ 2 * q ≤ 2266 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1283, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2267 : ∃ p q : ℕ, 2267 = p + q * OMA.S_oeis_a219052.c 2267 ∧ 2 * q ≤ 2267 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨613, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 : ∃ p q : ℕ, 2268 = p + q * OMA.S_oeis_a219052.c 2268 ∧ 2 * q ≤ 2268 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2269 : ∃ p q : ℕ, 2269 = p + q * OMA.S_oeis_a219052.c 2269 ∧ 2 * q ≤ 2269 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 : ∃ p q : ℕ, 2270 = p + q * OMA.S_oeis_a219052.c 2270 ∧ 2 * q ≤ 2270 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2271 : ∃ p q : ℕ, 2271 = p + q * OMA.S_oeis_a219052.c 2271 ∧ 2 * q ≤ 2271 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2272 : ∃ p q : ℕ, 2272 = p + q * OMA.S_oeis_a219052.c 2272 ∧ 2 * q ≤ 2272 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1181, 1091, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2273 : ∃ p q : ℕ, 2273 = p + q * OMA.S_oeis_a219052.c 2273 ∧ 2 * q ≤ 2273 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨379, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 : ∃ p q : ℕ, 2274 = p + q * OMA.S_oeis_a219052.c 2274 ∧ 2 * q ≤ 2274 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 1123, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2275 : ∃ p q : ℕ, 2275 = p + q * OMA.S_oeis_a219052.c 2275 ∧ 2 * q ≤ 2275 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨557, 859, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2276 : ∃ p q : ℕ, 2276 = p + q * OMA.S_oeis_a219052.c 2276 ∧ 2 * q ≤ 2276 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 1123, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2277 : ∃ p q : ℕ, 2277 = p + q * OMA.S_oeis_a219052.c 2277 ∧ 2 * q ≤ 2277 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2278 : ∃ p q : ℕ, 2278 = p + q * OMA.S_oeis_a219052.c 2278 ∧ 2 * q ≤ 2278 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 1061, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2279 : ∃ p q : ℕ, 2279 = p + q * OMA.S_oeis_a219052.c 2279 ∧ 2 * q ≤ 2279 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨397, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2280 : ∃ p q : ℕ, 2280 = p + q * OMA.S_oeis_a219052.c 2280 ∧ 2 * q ≤ 2280 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 1093, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2281 : ∃ p q : ℕ, 2281 = p + q * OMA.S_oeis_a219052.c 2281 ∧ 2 * q ≤ 2281 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 : ∃ p q : ℕ, 2282 = p + q * OMA.S_oeis_a219052.c 2282 ∧ 2 * q ≤ 2282 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2283 : ∃ p q : ℕ, 2283 = p + q * OMA.S_oeis_a219052.c 2283 ∧ 2 * q ≤ 2283 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2284 : ∃ p q : ℕ, 2284 = p + q * OMA.S_oeis_a219052.c 2284 ∧ 2 * q ≤ 2284 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1181, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2285 : ∃ p q : ℕ, 2285 = p + q * OMA.S_oeis_a219052.c 2285 ∧ 2 * q ≤ 2285 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2286 : ∃ p q : ℕ, 2286 = p + q * OMA.S_oeis_a219052.c 2286 ∧ 2 * q ≤ 2286 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1193, 1093, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2287 : ∃ p q : ℕ, 2287 = p + q * OMA.S_oeis_a219052.c 2287 ∧ 2 * q ≤ 2287 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨353, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 : ∃ p q : ℕ, 2288 = p + q * OMA.S_oeis_a219052.c 2288 ∧ 2 * q ≤ 2288 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1201, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2289 : ∃ p q : ℕ, 2289 = p + q * OMA.S_oeis_a219052.c 2289 ∧ 2 * q ≤ 2289 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨467, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2290 : ∃ p q : ℕ, 2290 = p + q * OMA.S_oeis_a219052.c 2290 ∧ 2 * q ≤ 2290 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2291 : ∃ p q : ℕ, 2291 = p + q * OMA.S_oeis_a219052.c 2291 ∧ 2 * q ≤ 2291 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨673, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2292 : ∃ p q : ℕ, 2292 = p + q * OMA.S_oeis_a219052.c 2292 ∧ 2 * q ≤ 2292 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1229, 1063, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2293 : ∃ p q : ℕ, 2293 = p + q * OMA.S_oeis_a219052.c 2293 ∧ 2 * q ≤ 2293 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨419, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 : ∃ p q : ℕ, 2294 = p + q * OMA.S_oeis_a219052.c 2294 ∧ 2 * q ≤ 2294 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1171, 1123, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2295 : ∃ p q : ℕ, 2295 = p + q * OMA.S_oeis_a219052.c 2295 ∧ 2 * q ≤ 2295 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨313, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2296 : ∃ p q : ℕ, 2296 = p + q * OMA.S_oeis_a219052.c 2296 ∧ 2 * q ≤ 2296 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 1109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2297 : ∃ p q : ℕ, 2297 = p + q * OMA.S_oeis_a219052.c 2297 ∧ 2 * q ≤ 2297 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨643, 827, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 : ∃ p q : ℕ, 2298 = p + q * OMA.S_oeis_a219052.c 2298 ∧ 2 * q ≤ 2298 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1181, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2299 : ∃ p q : ℕ, 2299 = p + q * OMA.S_oeis_a219052.c 2299 ∧ 2 * q ≤ 2299 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨641, 829, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2300 : ∃ p q : ℕ, 2300 = p + q * OMA.S_oeis_a219052.c 2300 ∧ 2 * q ≤ 2300 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1237, 1063, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2301 : ∃ p q : ℕ, 2301 = p + q * OMA.S_oeis_a219052.c 2301 ∧ 2 * q ≤ 2301 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2302 : ∃ p q : ℕ, 2302 = p + q * OMA.S_oeis_a219052.c 2302 ∧ 2 * q ≤ 2302 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1283, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2303 : ∃ p q : ℕ, 2303 = p + q * OMA.S_oeis_a219052.c 2303 ∧ 2 * q ≤ 2303 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨397, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2304 : ∃ p q : ℕ, 2304 = p + q * OMA.S_oeis_a219052.c 2304 ∧ 2 * q ≤ 2304 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 1151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2305 : ∃ p q : ℕ, 2305 = p + q * OMA.S_oeis_a219052.c 2305 ∧ 2 * q ≤ 2305 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨491, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2306 : ∃ p q : ℕ, 2306 = p + q * OMA.S_oeis_a219052.c 2306 ∧ 2 * q ≤ 2306 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1423, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2307 : ∃ p q : ℕ, 2307 = p + q * OMA.S_oeis_a219052.c 2307 ∧ 2 * q ≤ 2307 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨661, 823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2308 : ∃ p q : ℕ, 2308 = p + q * OMA.S_oeis_a219052.c 2308 ∧ 2 * q ≤ 2308 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 1091, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2309 : ∃ p q : ℕ, 2309 = p + q * OMA.S_oeis_a219052.c 2309 ∧ 2 * q ≤ 2309 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨283, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2310 : ∃ p q : ℕ, 2310 = p + q * OMA.S_oeis_a219052.c 2310 ∧ 2 * q ≤ 2310 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 1093, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2311 : ∃ p q : ℕ, 2311 = p + q * OMA.S_oeis_a219052.c 2311 ∧ 2 * q ≤ 2311 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨269, 1021, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2312 : ∃ p q : ℕ, 2312 = p + q * OMA.S_oeis_a219052.c 2312 ∧ 2 * q ≤ 2312 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1279, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2313 : ∃ p q : ℕ, 2313 = p + q * OMA.S_oeis_a219052.c 2313 ∧ 2 * q ≤ 2313 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨439, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2314 : ∃ p q : ℕ, 2314 = p + q * OMA.S_oeis_a219052.c 2314 ∧ 2 * q ≤ 2314 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1163, 1151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2315 : ∃ p q : ℕ, 2315 = p + q * OMA.S_oeis_a219052.c 2315 ∧ 2 * q ≤ 2315 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2316 : ∃ p q : ℕ, 2316 = p + q * OMA.S_oeis_a219052.c 2316 ∧ 2 * q ≤ 2316 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 1129, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2317 : ∃ p q : ℕ, 2317 = p + q * OMA.S_oeis_a219052.c 2317 ∧ 2 * q ≤ 2317 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨479, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2318 : ∃ p q : ℕ, 2318 = p + q * OMA.S_oeis_a219052.c 2318 ∧ 2 * q ≤ 2318 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1201, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2319 : ∃ p q : ℕ, 2319 = p + q * OMA.S_oeis_a219052.c 2319 ∧ 2 * q ≤ 2319 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2320 : ∃ p q : ℕ, 2320 = p + q * OMA.S_oeis_a219052.c 2320 ∧ 2 * q ≤ 2320 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2321 : ∃ p q : ℕ, 2321 = p + q * OMA.S_oeis_a219052.c 2321 ∧ 2 * q ≤ 2321 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2322 : ∃ p q : ℕ, 2322 = p + q * OMA.S_oeis_a219052.c 2322 ∧ 2 * q ≤ 2322 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 1091, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2323 : ∃ p q : ℕ, 2323 = p + q * OMA.S_oeis_a219052.c 2323 ∧ 2 * q ≤ 2323 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2324 : ∃ p q : ℕ, 2324 = p + q * OMA.S_oeis_a219052.c 2324 ∧ 2 * q ≤ 2324 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 1093, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2325 : ∃ p q : ℕ, 2325 = p + q * OMA.S_oeis_a219052.c 2325 ∧ 2 * q ≤ 2325 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨563, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2326 : ∃ p q : ℕ, 2326 = p + q * OMA.S_oeis_a219052.c 2326 ∧ 2 * q ≤ 2326 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1163, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2327 : ∃ p q : ℕ, 2327 = p + q * OMA.S_oeis_a219052.c 2327 ∧ 2 * q ≤ 2327 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2328 : ∃ p q : ℕ, 2328 = p + q * OMA.S_oeis_a219052.c 2328 ∧ 2 * q ≤ 2328 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1259, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2329 : ∃ p q : ℕ, 2329 = p + q * OMA.S_oeis_a219052.c 2329 ∧ 2 * q ≤ 2329 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨311, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2330 : ∃ p q : ℕ, 2330 = p + q * OMA.S_oeis_a219052.c 2330 ∧ 2 * q ≤ 2330 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1291, 1039, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2331 : ∃ p q : ℕ, 2331 = p + q * OMA.S_oeis_a219052.c 2331 ∧ 2 * q ≤ 2331 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨457, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2332 : ∃ p q : ℕ, 2332 = p + q * OMA.S_oeis_a219052.c 2332 ∧ 2 * q ≤ 2332 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1319, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2333 : ∃ p q : ℕ, 2333 = p + q * OMA.S_oeis_a219052.c 2333 ∧ 2 * q ≤ 2333 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2334 : ∃ p q : ℕ, 2334 = p + q * OMA.S_oeis_a219052.c 2334 ∧ 2 * q ≤ 2334 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2335 : ∃ p q : ℕ, 2335 = p + q * OMA.S_oeis_a219052.c 2335 ∧ 2 * q ≤ 2335 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨521, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2336 : ∃ p q : ℕ, 2336 = p + q * OMA.S_oeis_a219052.c 2336 ∧ 2 * q ≤ 2336 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1213, 1123, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2337 : ∃ p q : ℕ, 2337 = p + q * OMA.S_oeis_a219052.c 2337 ∧ 2 * q ≤ 2337 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2338 : ∃ p q : ℕ, 2338 = p + q * OMA.S_oeis_a219052.c 2338 ∧ 2 * q ≤ 2338 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1319, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2339 : ∃ p q : ℕ, 2339 = p + q * OMA.S_oeis_a219052.c 2339 ∧ 2 * q ≤ 2339 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨241, 1049, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2340 : ∃ p q : ℕ, 2340 = p + q * OMA.S_oeis_a219052.c 2340 ∧ 2 * q ≤ 2340 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 1123, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2341 : ∃ p q : ℕ, 2341 = p + q * OMA.S_oeis_a219052.c 2341 ∧ 2 * q ≤ 2341 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨467, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2342 : ∃ p q : ℕ, 2342 = p + q * OMA.S_oeis_a219052.c 2342 ∧ 2 * q ≤ 2342 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1249, 1093, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2343 : ∃ p q : ℕ, 2343 = p + q * OMA.S_oeis_a219052.c 2343 ∧ 2 * q ≤ 2343 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨277, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2344 : ∃ p q : ℕ, 2344 = p + q * OMA.S_oeis_a219052.c 2344 ∧ 2 * q ≤ 2344 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1283, 1061, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2345 : ∃ p q : ℕ, 2345 = p + q * OMA.S_oeis_a219052.c 2345 ∧ 2 * q ≤ 2345 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨523, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2346 : ∃ p q : ℕ, 2346 = p + q * OMA.S_oeis_a219052.c 2346 ∧ 2 * q ≤ 2346 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1237, 1109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2347 : ∃ p q : ℕ, 2347 = p + q * OMA.S_oeis_a219052.c 2347 ∧ 2 * q ≤ 2347 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨281, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2348 : ∃ p q : ℕ, 2348 = p + q * OMA.S_oeis_a219052.c 2348 ∧ 2 * q ≤ 2348 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1297, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2349 : ∃ p q : ℕ, 2349 = p + q * OMA.S_oeis_a219052.c 2349 ∧ 2 * q ≤ 2349 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨383, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2350 : ∃ p q : ℕ, 2350 = p + q * OMA.S_oeis_a219052.c 2350 ∧ 2 * q ≤ 2350 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1373, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2351 : ∃ p q : ℕ, 2351 = p + q * OMA.S_oeis_a219052.c 2351 ∧ 2 * q ≤ 2351 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨577, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2352 : ∃ p q : ℕ, 2352 = p + q * OMA.S_oeis_a219052.c 2352 ∧ 2 * q ≤ 2352 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1201, 1151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2353 : ∃ p q : ℕ, 2353 = p + q * OMA.S_oeis_a219052.c 2353 ∧ 2 * q ≤ 2353 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨479, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2354 : ∃ p q : ℕ, 2354 = p + q * OMA.S_oeis_a219052.c 2354 ∧ 2 * q ≤ 2354 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1201, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2355 : ∃ p q : ℕ, 2355 = p + q * OMA.S_oeis_a219052.c 2355 ∧ 2 * q ≤ 2355 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨541, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2356 : ∃ p q : ℕ, 2356 = p + q * OMA.S_oeis_a219052.c 2356 ∧ 2 * q ≤ 2356 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1499, 857, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2357 : ∃ p q : ℕ, 2357 = p + q * OMA.S_oeis_a219052.c 2357 ∧ 2 * q ≤ 2357 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨631, 863, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2358 : ∃ p q : ℕ, 2358 = p + q * OMA.S_oeis_a219052.c 2358 ∧ 2 * q ≤ 2358 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 1171, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2359 : ∃ p q : ℕ, 2359 = p + q * OMA.S_oeis_a219052.c 2359 ∧ 2 * q ≤ 2359 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨521, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2360 : ∃ p q : ℕ, 2360 = p + q * OMA.S_oeis_a219052.c 2360 ∧ 2 * q ≤ 2360 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 1129, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2361 : ∃ p q : ℕ, 2361 = p + q * OMA.S_oeis_a219052.c 2361 ∧ 2 * q ≤ 2361 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨367, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2362 : ∃ p q : ℕ, 2362 = p + q * OMA.S_oeis_a219052.c 2362 ∧ 2 * q ≤ 2362 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1409, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2363 : ∃ p q : ℕ, 2363 = p + q * OMA.S_oeis_a219052.c 2363 ∧ 2 * q ≤ 2363 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨457, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2364 : ∃ p q : ℕ, 2364 = p + q * OMA.S_oeis_a219052.c 2364 ∧ 2 * q ≤ 2364 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1277, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2365 : ∃ p q : ℕ, 2365 = p + q * OMA.S_oeis_a219052.c 2365 ∧ 2 * q ≤ 2365 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨491, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2366 : ∃ p q : ℕ, 2366 = p + q * OMA.S_oeis_a219052.c 2366 ∧ 2 * q ≤ 2366 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1249, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2367 : ∃ p q : ℕ, 2367 = p + q * OMA.S_oeis_a219052.c 2367 ∧ 2 * q ≤ 2367 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨241, 1063, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2368 : ∃ p q : ℕ, 2368 = p + q * OMA.S_oeis_a219052.c 2368 ∧ 2 * q ≤ 2368 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1277, 1091, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2369 : ∃ p q : ℕ, 2369 = p + q * OMA.S_oeis_a219052.c 2369 ∧ 2 * q ≤ 2369 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨331, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2370 : ∃ p q : ℕ, 2370 = p + q * OMA.S_oeis_a219052.c 2370 ∧ 2 * q ≤ 2370 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1279, 1091, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2371 : ∃ p q : ℕ, 2371 = p + q * OMA.S_oeis_a219052.c 2371 ∧ 2 * q ≤ 2371 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨617, 877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2372 : ∃ p q : ℕ, 2372 = p + q * OMA.S_oeis_a219052.c 2372 ∧ 2 * q ≤ 2372 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1201, 1171, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2373 : ∃ p q : ℕ, 2373 = p + q * OMA.S_oeis_a219052.c 2373 ∧ 2 * q ≤ 2373 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨491, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2374 : ∃ p q : ℕ, 2374 = p + q * OMA.S_oeis_a219052.c 2374 ∧ 2 * q ≤ 2374 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1283, 1091, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2375 : ∃ p q : ℕ, 2375 = p + q * OMA.S_oeis_a219052.c 2375 ∧ 2 * q ≤ 2375 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨421, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2376 : ∃ p q : ℕ, 2376 = p + q * OMA.S_oeis_a219052.c 2376 ∧ 2 * q ≤ 2376 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1289, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2377 : ∃ p q : ℕ, 2377 = p + q * OMA.S_oeis_a219052.c 2377 ∧ 2 * q ≤ 2377 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨383, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2378 : ∃ p q : ℕ, 2378 = p + q * OMA.S_oeis_a219052.c 2378 ∧ 2 * q ≤ 2378 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1327, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2379 : ∃ p q : ℕ, 2379 = p + q * OMA.S_oeis_a219052.c 2379 ∧ 2 * q ≤ 2379 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨521, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2380 : ∃ p q : ℕ, 2380 = p + q * OMA.S_oeis_a219052.c 2380 ∧ 2 * q ≤ 2380 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1229, 1151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2381 : ∃ p q : ℕ, 2381 = p + q * OMA.S_oeis_a219052.c 2381 ∧ 2 * q ≤ 2381 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨499, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2382 : ∃ p q : ℕ, 2382 = p + q * OMA.S_oeis_a219052.c 2382 ∧ 2 * q ≤ 2382 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 1151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2383 : ∃ p q : ℕ, 2383 = p + q * OMA.S_oeis_a219052.c 2383 ∧ 2 * q ≤ 2383 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨401, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2384 : ∃ p q : ℕ, 2384 = p + q * OMA.S_oeis_a219052.c 2384 ∧ 2 * q ≤ 2384 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1447, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2385 : ∃ p q : ℕ, 2385 = p + q * OMA.S_oeis_a219052.c 2385 ∧ 2 * q ≤ 2385 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨491, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2386 : ∃ p q : ℕ, 2386 = p + q * OMA.S_oeis_a219052.c 2386 ∧ 2 * q ≤ 2386 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1277, 1109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2387 : ∃ p q : ℕ, 2387 = p + q * OMA.S_oeis_a219052.c 2387 ∧ 2 * q ≤ 2387 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2388 : ∃ p q : ℕ, 2388 = p + q * OMA.S_oeis_a219052.c 2388 ∧ 2 * q ≤ 2388 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1291, 1097, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2389 : ∃ p q : ℕ, 2389 = p + q * OMA.S_oeis_a219052.c 2389 ∧ 2 * q ≤ 2389 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨263, 1063, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2390 : ∃ p q : ℕ, 2390 = p + q * OMA.S_oeis_a219052.c 2390 ∧ 2 * q ≤ 2390 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1327, 1063, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2391 : ∃ p q : ℕ, 2391 = p + q * OMA.S_oeis_a219052.c 2391 ∧ 2 * q ≤ 2391 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨449, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2392 : ∃ p q : ℕ, 2392 = p + q * OMA.S_oeis_a219052.c 2392 ∧ 2 * q ≤ 2392 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1229, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2393 : ∃ p q : ℕ, 2393 = p + q * OMA.S_oeis_a219052.c 2393 ∧ 2 * q ≤ 2393 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨439, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2394 : ∃ p q : ℕ, 2394 = p + q * OMA.S_oeis_a219052.c 2394 ∧ 2 * q ≤ 2394 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2395 : ∃ p q : ℕ, 2395 = p + q * OMA.S_oeis_a219052.c 2395 ∧ 2 * q ≤ 2395 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨521, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2396 : ∃ p q : ℕ, 2396 = p + q * OMA.S_oeis_a219052.c 2396 ∧ 2 * q ≤ 2396 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1327, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2397 : ∃ p q : ℕ, 2397 = p + q * OMA.S_oeis_a219052.c 2397 ∧ 2 * q ≤ 2397 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2398 : ∃ p q : ℕ, 2398 = p + q * OMA.S_oeis_a219052.c 2398 ∧ 2 * q ≤ 2398 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1511, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2399 : ∃ p q : ℕ, 2399 = p + q * OMA.S_oeis_a219052.c 2399 ∧ 2 * q ≤ 2399 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2400 : ∃ p q : ℕ, 2400 = p + q * OMA.S_oeis_a219052.c 2400 ∧ 2 * q ≤ 2400 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1283, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2401 : ∃ p q : ℕ, 2401 = p + q * OMA.S_oeis_a219052.c 2401 ∧ 2 * q ≤ 2401 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨467, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2402 : ∃ p q : ℕ, 2402 = p + q * OMA.S_oeis_a219052.c 2402 ∧ 2 * q ≤ 2402 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1279, 1123, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2403 : ∃ p q : ℕ, 2403 = p + q * OMA.S_oeis_a219052.c 2403 ∧ 2 * q ≤ 2403 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨409, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2404 : ∃ p q : ℕ, 2404 = p + q * OMA.S_oeis_a219052.c 2404 ∧ 2 * q ≤ 2404 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1721, 683, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2405 : ∃ p q : ℕ, 2405 = p + q * OMA.S_oeis_a219052.c 2405 ∧ 2 * q ≤ 2405 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨499, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2406 : ∃ p q : ℕ, 2406 = p + q * OMA.S_oeis_a219052.c 2406 ∧ 2 * q ≤ 2406 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1283, 1123, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2407 : ∃ p q : ℕ, 2407 = p + q * OMA.S_oeis_a219052.c 2407 ∧ 2 * q ≤ 2407 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2408 : ∃ p q : ℕ, 2408 = p + q * OMA.S_oeis_a219052.c 2408 ∧ 2 * q ≤ 2408 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1291, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2409 : ∃ p q : ℕ, 2409 = p + q * OMA.S_oeis_a219052.c 2409 ∧ 2 * q ≤ 2409 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2410 : ∃ p q : ℕ, 2410 = p + q * OMA.S_oeis_a219052.c 2410 ∧ 2 * q ≤ 2410 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1361, 1049, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2411 : ∃ p q : ℕ, 2411 = p + q * OMA.S_oeis_a219052.c 2411 ∧ 2 * q ≤ 2411 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨373, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2412 : ∃ p q : ℕ, 2412 = p + q * OMA.S_oeis_a219052.c 2412 ∧ 2 * q ≤ 2412 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1259, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2413 : ∃ p q : ℕ, 2413 = p + q * OMA.S_oeis_a219052.c 2413 ∧ 2 * q ≤ 2413 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2414 : ∃ p q : ℕ, 2414 = p + q * OMA.S_oeis_a219052.c 2414 ∧ 2 * q ≤ 2414 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1291, 1123, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2415 : ∃ p q : ℕ, 2415 = p + q * OMA.S_oeis_a219052.c 2415 ∧ 2 * q ≤ 2415 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨509, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2416 : ∃ p q : ℕ, 2416 = p + q * OMA.S_oeis_a219052.c 2416 ∧ 2 * q ≤ 2416 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1223, 1193, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2417 : ∃ p q : ℕ, 2417 = p + q * OMA.S_oeis_a219052.c 2417 ∧ 2 * q ≤ 2417 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨463, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2418 : ∃ p q : ℕ, 2418 = p + q * OMA.S_oeis_a219052.c 2418 ∧ 2 * q ≤ 2418 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 1187, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2419 : ∃ p q : ℕ, 2419 = p + q * OMA.S_oeis_a219052.c 2419 ∧ 2 * q ≤ 2419 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨317, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2420 : ∃ p q : ℕ, 2420 = p + q * OMA.S_oeis_a219052.c 2420 ∧ 2 * q ≤ 2420 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1249, 1171, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2421 : ∃ p q : ℕ, 2421 = p + q * OMA.S_oeis_a219052.c 2421 ∧ 2 * q ≤ 2421 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨487, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2422 : ∃ p q : ℕ, 2422 = p + q * OMA.S_oeis_a219052.c 2422 ∧ 2 * q ≤ 2422 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1373, 1049, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2423 : ∃ p q : ℕ, 2423 = p + q * OMA.S_oeis_a219052.c 2423 ∧ 2 * q ≤ 2423 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨541, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2424 : ∃ p q : ℕ, 2424 = p + q * OMA.S_oeis_a219052.c 2424 ∧ 2 * q ≤ 2424 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1223, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2425 : ∃ p q : ℕ, 2425 = p + q * OMA.S_oeis_a219052.c 2425 ∧ 2 * q ≤ 2425 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨347, 1039, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2426 : ∃ p q : ℕ, 2426 = p + q * OMA.S_oeis_a219052.c 2426 ∧ 2 * q ≤ 2426 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1753, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2427 : ∃ p q : ℕ, 2427 = p + q * OMA.S_oeis_a219052.c 2427 ∧ 2 * q ≤ 2427 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2428 : ∃ p q : ℕ, 2428 = p + q * OMA.S_oeis_a219052.c 2428 ∧ 2 * q ≤ 2428 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1277, 1151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2429 : ∃ p q : ℕ, 2429 = p + q * OMA.S_oeis_a219052.c 2429 ∧ 2 * q ≤ 2429 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨487, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2430 : ∃ p q : ℕ, 2430 = p + q * OMA.S_oeis_a219052.c 2430 ∧ 2 * q ≤ 2430 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1277, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2431 : ∃ p q : ℕ, 2431 = p + q * OMA.S_oeis_a219052.c 2431 ∧ 2 * q ≤ 2431 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨389, 1021, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2432 : ∃ p q : ℕ, 2432 = p + q * OMA.S_oeis_a219052.c 2432 ∧ 2 * q ≤ 2432 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2433 : ∃ p q : ℕ, 2433 = p + q * OMA.S_oeis_a219052.c 2433 ∧ 2 * q ≤ 2433 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨479, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2434 : ∃ p q : ℕ, 2434 = p + q * OMA.S_oeis_a219052.c 2434 ∧ 2 * q ≤ 2434 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1553, 881, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2435 : ∃ p q : ℕ, 2435 = p + q * OMA.S_oeis_a219052.c 2435 ∧ 2 * q ≤ 2435 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨661, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2436 : ∃ p q : ℕ, 2436 = p + q * OMA.S_oeis_a219052.c 2436 ∧ 2 * q ≤ 2436 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1319, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2437 : ∃ p q : ℕ, 2437 = p + q * OMA.S_oeis_a219052.c 2437 ∧ 2 * q ≤ 2437 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨599, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2438 : ∃ p q : ℕ, 2438 = p + q * OMA.S_oeis_a219052.c 2438 ∧ 2 * q ≤ 2438 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1321, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2439 : ∃ p q : ℕ, 2439 = p + q * OMA.S_oeis_a219052.c 2439 ∧ 2 * q ≤ 2439 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨457, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2440 : ∃ p q : ℕ, 2440 = p + q * OMA.S_oeis_a219052.c 2440 ∧ 2 * q ≤ 2440 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1259, 1181, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2441 : ∃ p q : ℕ, 2441 = p + q * OMA.S_oeis_a219052.c 2441 ∧ 2 * q ≤ 2441 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨619, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2442 : ∃ p q : ℕ, 2442 = p + q * OMA.S_oeis_a219052.c 2442 ∧ 2 * q ≤ 2442 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1291, 1151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2443 : ∃ p q : ℕ, 2443 = p + q * OMA.S_oeis_a219052.c 2443 ∧ 2 * q ≤ 2443 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨461, 991, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2444 : ∃ p q : ℕ, 2444 = p + q * OMA.S_oeis_a219052.c 2444 ∧ 2 * q ≤ 2444 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 1213, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2445 : ∃ p q : ℕ, 2445 = p + q * OMA.S_oeis_a219052.c 2445 ∧ 2 * q ≤ 2445 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2446 : ∃ p q : ℕ, 2446 = p + q * OMA.S_oeis_a219052.c 2446 ∧ 2 * q ≤ 2446 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1283, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2447 : ∃ p q : ℕ, 2447 = p + q * OMA.S_oeis_a219052.c 2447 ∧ 2 * q ≤ 2447 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨541, 953, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2448 : ∃ p q : ℕ, 2448 = p + q * OMA.S_oeis_a219052.c 2448 ∧ 2 * q ≤ 2448 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1231, 1217, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2449 : ∃ p q : ℕ, 2449 = p + q * OMA.S_oeis_a219052.c 2449 ∧ 2 * q ≤ 2449 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨431, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2450 : ∃ p q : ℕ, 2450 = p + q * OMA.S_oeis_a219052.c 2450 ∧ 2 * q ≤ 2450 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1249, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2451 : ∃ p q : ℕ, 2451 = p + q * OMA.S_oeis_a219052.c 2451 ∧ 2 * q ≤ 2451 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨457, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2452 : ∃ p q : ℕ, 2452 = p + q * OMA.S_oeis_a219052.c 2452 ∧ 2 * q ≤ 2452 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1439, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2453 : ∃ p q : ℕ, 2453 = p + q * OMA.S_oeis_a219052.c 2453 ∧ 2 * q ≤ 2453 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨487, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2454 : ∃ p q : ℕ, 2454 = p + q * OMA.S_oeis_a219052.c 2454 ∧ 2 * q ≤ 2454 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1237, 1217, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2455 : ∃ p q : ℕ, 2455 = p + q * OMA.S_oeis_a219052.c 2455 ∧ 2 * q ≤ 2455 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨521, 967, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2456 : ∃ p q : ℕ, 2456 = p + q * OMA.S_oeis_a219052.c 2456 ∧ 2 * q ≤ 2456 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1423, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2457 : ∃ p q : ℕ, 2457 = p + q * OMA.S_oeis_a219052.c 2457 ∧ 2 * q ≤ 2457 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨503, 977, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2458 : ∃ p q : ℕ, 2458 = p + q * OMA.S_oeis_a219052.c 2458 ∧ 2 * q ≤ 2458 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1439, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2459 : ∃ p q : ℕ, 2459 = p + q * OMA.S_oeis_a219052.c 2459 ∧ 2 * q ≤ 2459 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨433, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2460 : ∃ p q : ℕ, 2460 = p + q * OMA.S_oeis_a219052.c 2460 ∧ 2 * q ≤ 2460 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1409, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2461 : ∃ p q : ℕ, 2461 = p + q * OMA.S_oeis_a219052.c 2461 ∧ 2 * q ≤ 2461 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨587, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2462 : ∃ p q : ℕ, 2462 = p + q * OMA.S_oeis_a219052.c 2462 ∧ 2 * q ≤ 2462 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1291, 1171, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2463 : ∃ p q : ℕ, 2463 = p + q * OMA.S_oeis_a219052.c 2463 ∧ 2 * q ≤ 2463 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨521, 971, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2464 : ∃ p q : ℕ, 2464 = p + q * OMA.S_oeis_a219052.c 2464 ∧ 2 * q ≤ 2464 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1301, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2465 : ∃ p q : ℕ, 2465 = p + q * OMA.S_oeis_a219052.c 2465 ∧ 2 * q ≤ 2465 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨643, 911, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2466 : ∃ p q : ℕ, 2466 = p + q * OMA.S_oeis_a219052.c 2466 ∧ 2 * q ≤ 2466 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1483, 983, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2467 : ∃ p q : ℕ, 2467 = p + q * OMA.S_oeis_a219052.c 2467 ∧ 2 * q ≤ 2467 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨593, 937, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2468 : ∃ p q : ℕ, 2468 = p + q * OMA.S_oeis_a219052.c 2468 ∧ 2 * q ≤ 2468 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1399, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1235_1284 (n : ℕ) (hlo : 1235 ≤ n) (hhi : n ≤ 1284) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
  · exact exists_1275
  · exact exists_1276
  · exact exists_1277
  · exact exists_1278
  · exact exists_1279
  · exact exists_1280
  · exact exists_1281
  · exact exists_1282
  · exact exists_1283
  · exact exists_1284

private theorem block_1285_1334 (n : ℕ) (hlo : 1285 ≤ n) (hhi : n ≤ 1334) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1285
  · exact exists_1286
  · exact exists_1287
  · exact exists_1288
  · exact exists_1289
  · exact exists_1290
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304
  · exact exists_1305
  · exact exists_1306
  · exact exists_1307
  · exact exists_1308
  · exact exists_1309
  · exact exists_1310
  · exact exists_1311
  · exact exists_1312
  · exact exists_1313
  · exact exists_1314
  · exact exists_1315
  · exact exists_1316
  · exact exists_1317
  · exact exists_1318
  · exact exists_1319
  · exact exists_1320
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
  · exact exists_1325
  · exact exists_1326
  · exact exists_1327
  · exact exists_1328
  · exact exists_1329
  · exact exists_1330
  · exact exists_1331
  · exact exists_1332
  · exact exists_1333
  · exact exists_1334

private theorem block_1335_1384 (n : ℕ) (hlo : 1335 ≤ n) (hhi : n ≤ 1384) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1335
  · exact exists_1336
  · exact exists_1337
  · exact exists_1338
  · exact exists_1339
  · exact exists_1340
  · exact exists_1341
  · exact exists_1342
  · exact exists_1343
  · exact exists_1344
  · exact exists_1345
  · exact exists_1346
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350
  · exact exists_1351
  · exact exists_1352
  · exact exists_1353
  · exact exists_1354
  · exact exists_1355
  · exact exists_1356
  · exact exists_1357
  · exact exists_1358
  · exact exists_1359
  · exact exists_1360
  · exact exists_1361
  · exact exists_1362
  · exact exists_1363
  · exact exists_1364
  · exact exists_1365
  · exact exists_1366
  · exact exists_1367
  · exact exists_1368
  · exact exists_1369
  · exact exists_1370
  · exact exists_1371
  · exact exists_1372
  · exact exists_1373
  · exact exists_1374
  · exact exists_1375
  · exact exists_1376
  · exact exists_1377
  · exact exists_1378
  · exact exists_1379
  · exact exists_1380
  · exact exists_1381
  · exact exists_1382
  · exact exists_1383
  · exact exists_1384

private theorem block_1385_1434 (n : ℕ) (hlo : 1385 ≤ n) (hhi : n ≤ 1434) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1385
  · exact exists_1386
  · exact exists_1387
  · exact exists_1388
  · exact exists_1389
  · exact exists_1390
  · exact exists_1391
  · exact exists_1392
  · exact exists_1393
  · exact exists_1394
  · exact exists_1395
  · exact exists_1396
  · exact exists_1397
  · exact exists_1398
  · exact exists_1399
  · exact exists_1400
  · exact exists_1401
  · exact exists_1402
  · exact exists_1403
  · exact exists_1404
  · exact exists_1405
  · exact exists_1406
  · exact exists_1407
  · exact exists_1408
  · exact exists_1409
  · exact exists_1410
  · exact exists_1411
  · exact exists_1412
  · exact exists_1413
  · exact exists_1414
  · exact exists_1415
  · exact exists_1416
  · exact exists_1417
  · exact exists_1418
  · exact exists_1419
  · exact exists_1420
  · exact exists_1421
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
  · exact exists_1425
  · exact exists_1426
  · exact exists_1427
  · exact exists_1428
  · exact exists_1429
  · exact exists_1430
  · exact exists_1431
  · exact exists_1432
  · exact exists_1433
  · exact exists_1434

private theorem block_1435_1484 (n : ℕ) (hlo : 1435 ≤ n) (hhi : n ≤ 1484) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1435
  · exact exists_1436
  · exact exists_1437
  · exact exists_1438
  · exact exists_1439
  · exact exists_1440
  · exact exists_1441
  · exact exists_1442
  · exact exists_1443
  · exact exists_1444
  · exact exists_1445
  · exact exists_1446
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450
  · exact exists_1451
  · exact exists_1452
  · exact exists_1453
  · exact exists_1454
  · exact exists_1455
  · exact exists_1456
  · exact exists_1457
  · exact exists_1458
  · exact exists_1459
  · exact exists_1460
  · exact exists_1461
  · exact exists_1462
  · exact exists_1463
  · exact exists_1464
  · exact exists_1465
  · exact exists_1466
  · exact exists_1467
  · exact exists_1468
  · exact exists_1469
  · exact exists_1470
  · exact exists_1471
  · exact exists_1472
  · exact exists_1473
  · exact exists_1474
  · exact exists_1475
  · exact exists_1476
  · exact exists_1477
  · exact exists_1478
  · exact exists_1479
  · exact exists_1480
  · exact exists_1481
  · exact exists_1482
  · exact exists_1483
  · exact exists_1484

private theorem block_1485_1534 (n : ℕ) (hlo : 1485 ≤ n) (hhi : n ≤ 1534) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1485
  · exact exists_1486
  · exact exists_1487
  · exact exists_1488
  · exact exists_1489
  · exact exists_1490
  · exact exists_1491
  · exact exists_1492
  · exact exists_1493
  · exact exists_1494
  · exact exists_1495
  · exact exists_1496
  · exact exists_1497
  · exact exists_1498
  · exact exists_1499
  · exact exists_1500
  · exact exists_1501
  · exact exists_1502
  · exact exists_1503
  · exact exists_1504
  · exact exists_1505
  · exact exists_1506
  · exact exists_1507
  · exact exists_1508
  · exact exists_1509
  · exact exists_1510
  · exact exists_1511
  · exact exists_1512
  · exact exists_1513
  · exact exists_1514
  · exact exists_1515
  · exact exists_1516
  · exact exists_1517
  · exact exists_1518
  · exact exists_1519
  · exact exists_1520
  · exact exists_1521
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
  · exact exists_1526
  · exact exists_1527
  · exact exists_1528
  · exact exists_1529
  · exact exists_1530
  · exact exists_1531
  · exact exists_1532
  · exact exists_1533
  · exact exists_1534

private theorem block_1535_1584 (n : ℕ) (hlo : 1535 ≤ n) (hhi : n ≤ 1584) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1535
  · exact exists_1536
  · exact exists_1537
  · exact exists_1538
  · exact exists_1539
  · exact exists_1540
  · exact exists_1541
  · exact exists_1542
  · exact exists_1543
  · exact exists_1544
  · exact exists_1545
  · exact exists_1546
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550
  · exact exists_1551
  · exact exists_1552
  · exact exists_1553
  · exact exists_1554
  · exact exists_1555
  · exact exists_1556
  · exact exists_1557
  · exact exists_1558
  · exact exists_1559
  · exact exists_1560
  · exact exists_1561
  · exact exists_1562
  · exact exists_1563
  · exact exists_1564
  · exact exists_1565
  · exact exists_1566
  · exact exists_1567
  · exact exists_1568
  · exact exists_1569
  · exact exists_1570
  · exact exists_1571
  · exact exists_1572
  · exact exists_1573
  · exact exists_1574
  · exact exists_1575
  · exact exists_1576
  · exact exists_1577
  · exact exists_1578
  · exact exists_1579
  · exact exists_1580
  · exact exists_1581
  · exact exists_1582
  · exact exists_1583
  · exact exists_1584

private theorem block_1585_1634 (n : ℕ) (hlo : 1585 ≤ n) (hhi : n ≤ 1634) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1585
  · exact exists_1586
  · exact exists_1587
  · exact exists_1588
  · exact exists_1589
  · exact exists_1590
  · exact exists_1591
  · exact exists_1592
  · exact exists_1593
  · exact exists_1594
  · exact exists_1595
  · exact exists_1596
  · exact exists_1597
  · exact exists_1598
  · exact exists_1599
  · exact exists_1600
  · exact exists_1601
  · exact exists_1602
  · exact exists_1603
  · exact exists_1604
  · exact exists_1605
  · exact exists_1606
  · exact exists_1607
  · exact exists_1608
  · exact exists_1609
  · exact exists_1610
  · exact exists_1611
  · exact exists_1612
  · exact exists_1613
  · exact exists_1614
  · exact exists_1615
  · exact exists_1616
  · exact exists_1617
  · exact exists_1618
  · exact exists_1619
  · exact exists_1620
  · exact exists_1621
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
  · exact exists_1626
  · exact exists_1627
  · exact exists_1628
  · exact exists_1629
  · exact exists_1630
  · exact exists_1631
  · exact exists_1632
  · exact exists_1633
  · exact exists_1634

private theorem block_1635_1684 (n : ℕ) (hlo : 1635 ≤ n) (hhi : n ≤ 1684) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1635
  · exact exists_1636
  · exact exists_1637
  · exact exists_1638
  · exact exists_1639
  · exact exists_1640
  · exact exists_1641
  · exact exists_1642
  · exact exists_1643
  · exact exists_1644
  · exact exists_1645
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
  · exact exists_1651
  · exact exists_1652
  · exact exists_1653
  · exact exists_1654
  · exact exists_1655
  · exact exists_1656
  · exact exists_1657
  · exact exists_1658
  · exact exists_1659
  · exact exists_1660
  · exact exists_1661
  · exact exists_1662
  · exact exists_1663
  · exact exists_1664
  · exact exists_1665
  · exact exists_1666
  · exact exists_1667
  · exact exists_1668
  · exact exists_1669
  · exact exists_1670
  · exact exists_1671
  · exact exists_1672
  · exact exists_1673
  · exact exists_1674
  · exact exists_1675
  · exact exists_1676
  · exact exists_1677
  · exact exists_1678
  · exact exists_1679
  · exact exists_1680
  · exact exists_1681
  · exact exists_1682
  · exact exists_1683
  · exact exists_1684

private theorem block_1685_1734 (n : ℕ) (hlo : 1685 ≤ n) (hhi : n ≤ 1734) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1685
  · exact exists_1686
  · exact exists_1687
  · exact exists_1688
  · exact exists_1689
  · exact exists_1690
  · exact exists_1691
  · exact exists_1692
  · exact exists_1693
  · exact exists_1694
  · exact exists_1695
  · exact exists_1696
  · exact exists_1697
  · exact exists_1698
  · exact exists_1699
  · exact exists_1700
  · exact exists_1701
  · exact exists_1702
  · exact exists_1703
  · exact exists_1704
  · exact exists_1705
  · exact exists_1706
  · exact exists_1707
  · exact exists_1708
  · exact exists_1709
  · exact exists_1710
  · exact exists_1711
  · exact exists_1712
  · exact exists_1713
  · exact exists_1714
  · exact exists_1715
  · exact exists_1716
  · exact exists_1717
  · exact exists_1718
  · exact exists_1719
  · exact exists_1720
  · exact exists_1721
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
  · exact exists_1726
  · exact exists_1727
  · exact exists_1728
  · exact exists_1729
  · exact exists_1730
  · exact exists_1731
  · exact exists_1732
  · exact exists_1733
  · exact exists_1734

private theorem block_1735_1784 (n : ℕ) (hlo : 1735 ≤ n) (hhi : n ≤ 1784) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1735
  · exact exists_1736
  · exact exists_1737
  · exact exists_1738
  · exact exists_1739
  · exact exists_1740
  · exact exists_1741
  · exact exists_1742
  · exact exists_1743
  · exact exists_1744
  · exact exists_1745
  · exact exists_1746
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750
  · exact exists_1751
  · exact exists_1752
  · exact exists_1753
  · exact exists_1754
  · exact exists_1755
  · exact exists_1756
  · exact exists_1757
  · exact exists_1758
  · exact exists_1759
  · exact exists_1760
  · exact exists_1761
  · exact exists_1762
  · exact exists_1763
  · exact exists_1764
  · exact exists_1765
  · exact exists_1766
  · exact exists_1767
  · exact exists_1768
  · exact exists_1769
  · exact exists_1770
  · exact exists_1771
  · exact exists_1772
  · exact exists_1773
  · exact exists_1774
  · exact exists_1775
  · exact exists_1776
  · exact exists_1777
  · exact exists_1778
  · exact exists_1779
  · exact exists_1780
  · exact exists_1781
  · exact exists_1782
  · exact exists_1783
  · exact exists_1784

private theorem block_1785_1834 (n : ℕ) (hlo : 1785 ≤ n) (hhi : n ≤ 1834) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1785
  · exact exists_1786
  · exact exists_1787
  · exact exists_1788
  · exact exists_1789
  · exact exists_1790
  · exact exists_1791
  · exact exists_1792
  · exact exists_1793
  · exact exists_1794
  · exact exists_1795
  · exact exists_1796
  · exact exists_1797
  · exact exists_1798
  · exact exists_1799
  · exact exists_1800
  · exact exists_1801
  · exact exists_1802
  · exact exists_1803
  · exact exists_1804
  · exact exists_1805
  · exact exists_1806
  · exact exists_1807
  · exact exists_1808
  · exact exists_1809
  · exact exists_1810
  · exact exists_1811
  · exact exists_1812
  · exact exists_1813
  · exact exists_1814
  · exact exists_1815
  · exact exists_1816
  · exact exists_1817
  · exact exists_1818
  · exact exists_1819
  · exact exists_1820
  · exact exists_1821
  · exact exists_1822
  · exact exists_1823
  · exact exists_1824
  · exact exists_1825
  · exact exists_1826
  · exact exists_1827
  · exact exists_1828
  · exact exists_1829
  · exact exists_1830
  · exact exists_1831
  · exact exists_1832
  · exact exists_1833
  · exact exists_1834

private theorem block_1835_1884 (n : ℕ) (hlo : 1835 ≤ n) (hhi : n ≤ 1884) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1835
  · exact exists_1836
  · exact exists_1837
  · exact exists_1838
  · exact exists_1839
  · exact exists_1840
  · exact exists_1841
  · exact exists_1842
  · exact exists_1843
  · exact exists_1844
  · exact exists_1845
  · exact exists_1846
  · exact exists_1847
  · exact exists_1848
  · exact exists_1849
  · exact exists_1850
  · exact exists_1851
  · exact exists_1852
  · exact exists_1853
  · exact exists_1854
  · exact exists_1855
  · exact exists_1856
  · exact exists_1857
  · exact exists_1858
  · exact exists_1859
  · exact exists_1860
  · exact exists_1861
  · exact exists_1862
  · exact exists_1863
  · exact exists_1864
  · exact exists_1865
  · exact exists_1866
  · exact exists_1867
  · exact exists_1868
  · exact exists_1869
  · exact exists_1870
  · exact exists_1871
  · exact exists_1872
  · exact exists_1873
  · exact exists_1874
  · exact exists_1875
  · exact exists_1876
  · exact exists_1877
  · exact exists_1878
  · exact exists_1879
  · exact exists_1880
  · exact exists_1881
  · exact exists_1882
  · exact exists_1883
  · exact exists_1884

private theorem block_1885_1934 (n : ℕ) (hlo : 1885 ≤ n) (hhi : n ≤ 1934) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1885
  · exact exists_1886
  · exact exists_1887
  · exact exists_1888
  · exact exists_1889
  · exact exists_1890
  · exact exists_1891
  · exact exists_1892
  · exact exists_1893
  · exact exists_1894
  · exact exists_1895
  · exact exists_1896
  · exact exists_1897
  · exact exists_1898
  · exact exists_1899
  · exact exists_1900
  · exact exists_1901
  · exact exists_1902
  · exact exists_1903
  · exact exists_1904
  · exact exists_1905
  · exact exists_1906
  · exact exists_1907
  · exact exists_1908
  · exact exists_1909
  · exact exists_1910
  · exact exists_1911
  · exact exists_1912
  · exact exists_1913
  · exact exists_1914
  · exact exists_1915
  · exact exists_1916
  · exact exists_1917
  · exact exists_1918
  · exact exists_1919
  · exact exists_1920
  · exact exists_1921
  · exact exists_1922
  · exact exists_1923
  · exact exists_1924
  · exact exists_1925
  · exact exists_1926
  · exact exists_1927
  · exact exists_1928
  · exact exists_1929
  · exact exists_1930
  · exact exists_1931
  · exact exists_1932
  · exact exists_1933
  · exact exists_1934

private theorem block_1935_1984 (n : ℕ) (hlo : 1935 ≤ n) (hhi : n ≤ 1984) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1935
  · exact exists_1936
  · exact exists_1937
  · exact exists_1938
  · exact exists_1939
  · exact exists_1940
  · exact exists_1941
  · exact exists_1942
  · exact exists_1943
  · exact exists_1944
  · exact exists_1945
  · exact exists_1946
  · exact exists_1947
  · exact exists_1948
  · exact exists_1949
  · exact exists_1950
  · exact exists_1951
  · exact exists_1952
  · exact exists_1953
  · exact exists_1954
  · exact exists_1955
  · exact exists_1956
  · exact exists_1957
  · exact exists_1958
  · exact exists_1959
  · exact exists_1960
  · exact exists_1961
  · exact exists_1962
  · exact exists_1963
  · exact exists_1964
  · exact exists_1965
  · exact exists_1966
  · exact exists_1967
  · exact exists_1968
  · exact exists_1969
  · exact exists_1970
  · exact exists_1971
  · exact exists_1972
  · exact exists_1973
  · exact exists_1974
  · exact exists_1975
  · exact exists_1976
  · exact exists_1977
  · exact exists_1978
  · exact exists_1979
  · exact exists_1980
  · exact exists_1981
  · exact exists_1982
  · exact exists_1983
  · exact exists_1984

private theorem block_1985_2034 (n : ℕ) (hlo : 1985 ≤ n) (hhi : n ≤ 2034) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1985
  · exact exists_1986
  · exact exists_1987
  · exact exists_1988
  · exact exists_1989
  · exact exists_1990
  · exact exists_1991
  · exact exists_1992
  · exact exists_1993
  · exact exists_1994
  · exact exists_1995
  · exact exists_1996
  · exact exists_1997
  · exact exists_1998
  · exact exists_1999
  · exact exists_2000
  · exact exists_2001
  · exact exists_2002
  · exact exists_2003
  · exact exists_2004
  · exact exists_2005
  · exact exists_2006
  · exact exists_2007
  · exact exists_2008
  · exact exists_2009
  · exact exists_2010
  · exact exists_2011
  · exact exists_2012
  · exact exists_2013
  · exact exists_2014
  · exact exists_2015
  · exact exists_2016
  · exact exists_2017
  · exact exists_2018
  · exact exists_2019
  · exact exists_2020
  · exact exists_2021
  · exact exists_2022
  · exact exists_2023
  · exact exists_2024
  · exact exists_2025
  · exact exists_2026
  · exact exists_2027
  · exact exists_2028
  · exact exists_2029
  · exact exists_2030
  · exact exists_2031
  · exact exists_2032
  · exact exists_2033
  · exact exists_2034

private theorem block_2035_2084 (n : ℕ) (hlo : 2035 ≤ n) (hhi : n ≤ 2084) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_2035
  · exact exists_2036
  · exact exists_2037
  · exact exists_2038
  · exact exists_2039
  · exact exists_2040
  · exact exists_2041
  · exact exists_2042
  · exact exists_2043
  · exact exists_2044
  · exact exists_2045
  · exact exists_2046
  · exact exists_2047
  · exact exists_2048
  · exact exists_2049
  · exact exists_2050
  · exact exists_2051
  · exact exists_2052
  · exact exists_2053
  · exact exists_2054
  · exact exists_2055
  · exact exists_2056
  · exact exists_2057
  · exact exists_2058
  · exact exists_2059
  · exact exists_2060
  · exact exists_2061
  · exact exists_2062
  · exact exists_2063
  · exact exists_2064
  · exact exists_2065
  · exact exists_2066
  · exact exists_2067
  · exact exists_2068
  · exact exists_2069
  · exact exists_2070
  · exact exists_2071
  · exact exists_2072
  · exact exists_2073
  · exact exists_2074
  · exact exists_2075
  · exact exists_2076
  · exact exists_2077
  · exact exists_2078
  · exact exists_2079
  · exact exists_2080
  · exact exists_2081
  · exact exists_2082
  · exact exists_2083
  · exact exists_2084

private theorem block_2085_2134 (n : ℕ) (hlo : 2085 ≤ n) (hhi : n ≤ 2134) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_2085
  · exact exists_2086
  · exact exists_2087
  · exact exists_2088
  · exact exists_2089
  · exact exists_2090
  · exact exists_2091
  · exact exists_2092
  · exact exists_2093
  · exact exists_2094
  · exact exists_2095
  · exact exists_2096
  · exact exists_2097
  · exact exists_2098
  · exact exists_2099
  · exact exists_2100
  · exact exists_2101
  · exact exists_2102
  · exact exists_2103
  · exact exists_2104
  · exact exists_2105
  · exact exists_2106
  · exact exists_2107
  · exact exists_2108
  · exact exists_2109
  · exact exists_2110
  · exact exists_2111
  · exact exists_2112
  · exact exists_2113
  · exact exists_2114
  · exact exists_2115
  · exact exists_2116
  · exact exists_2117
  · exact exists_2118
  · exact exists_2119
  · exact exists_2120
  · exact exists_2121
  · exact exists_2122
  · exact exists_2123
  · exact exists_2124
  · exact exists_2125
  · exact exists_2126
  · exact exists_2127
  · exact exists_2128
  · exact exists_2129
  · exact exists_2130
  · exact exists_2131
  · exact exists_2132
  · exact exists_2133
  · exact exists_2134

private theorem block_2135_2184 (n : ℕ) (hlo : 2135 ≤ n) (hhi : n ≤ 2184) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_2135
  · exact exists_2136
  · exact exists_2137
  · exact exists_2138
  · exact exists_2139
  · exact exists_2140
  · exact exists_2141
  · exact exists_2142
  · exact exists_2143
  · exact exists_2144
  · exact exists_2145
  · exact exists_2146
  · exact exists_2147
  · exact exists_2148
  · exact exists_2149
  · exact exists_2150
  · exact exists_2151
  · exact exists_2152
  · exact exists_2153
  · exact exists_2154
  · exact exists_2155
  · exact exists_2156
  · exact exists_2157
  · exact exists_2158
  · exact exists_2159
  · exact exists_2160
  · exact exists_2161
  · exact exists_2162
  · exact exists_2163
  · exact exists_2164
  · exact exists_2165
  · exact exists_2166
  · exact exists_2167
  · exact exists_2168
  · exact exists_2169
  · exact exists_2170
  · exact exists_2171
  · exact exists_2172
  · exact exists_2173
  · exact exists_2174
  · exact exists_2175
  · exact exists_2176
  · exact exists_2177
  · exact exists_2178
  · exact exists_2179
  · exact exists_2180
  · exact exists_2181
  · exact exists_2182
  · exact exists_2183
  · exact exists_2184

private theorem block_2185_2234 (n : ℕ) (hlo : 2185 ≤ n) (hhi : n ≤ 2234) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_2185
  · exact exists_2186
  · exact exists_2187
  · exact exists_2188
  · exact exists_2189
  · exact exists_2190
  · exact exists_2191
  · exact exists_2192
  · exact exists_2193
  · exact exists_2194
  · exact exists_2195
  · exact exists_2196
  · exact exists_2197
  · exact exists_2198
  · exact exists_2199
  · exact exists_2200
  · exact exists_2201
  · exact exists_2202
  · exact exists_2203
  · exact exists_2204
  · exact exists_2205
  · exact exists_2206
  · exact exists_2207
  · exact exists_2208
  · exact exists_2209
  · exact exists_2210
  · exact exists_2211
  · exact exists_2212
  · exact exists_2213
  · exact exists_2214
  · exact exists_2215
  · exact exists_2216
  · exact exists_2217
  · exact exists_2218
  · exact exists_2219
  · exact exists_2220
  · exact exists_2221
  · exact exists_2222
  · exact exists_2223
  · exact exists_2224
  · exact exists_2225
  · exact exists_2226
  · exact exists_2227
  · exact exists_2228
  · exact exists_2229
  · exact exists_2230
  · exact exists_2231
  · exact exists_2232
  · exact exists_2233
  · exact exists_2234

private theorem block_2235_2284 (n : ℕ) (hlo : 2235 ≤ n) (hhi : n ≤ 2284) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_2235
  · exact exists_2236
  · exact exists_2237
  · exact exists_2238
  · exact exists_2239
  · exact exists_2240
  · exact exists_2241
  · exact exists_2242
  · exact exists_2243
  · exact exists_2244
  · exact exists_2245
  · exact exists_2246
  · exact exists_2247
  · exact exists_2248
  · exact exists_2249
  · exact exists_2250
  · exact exists_2251
  · exact exists_2252
  · exact exists_2253
  · exact exists_2254
  · exact exists_2255
  · exact exists_2256
  · exact exists_2257
  · exact exists_2258
  · exact exists_2259
  · exact exists_2260
  · exact exists_2261
  · exact exists_2262
  · exact exists_2263
  · exact exists_2264
  · exact exists_2265
  · exact exists_2266
  · exact exists_2267
  · exact exists_2268
  · exact exists_2269
  · exact exists_2270
  · exact exists_2271
  · exact exists_2272
  · exact exists_2273
  · exact exists_2274
  · exact exists_2275
  · exact exists_2276
  · exact exists_2277
  · exact exists_2278
  · exact exists_2279
  · exact exists_2280
  · exact exists_2281
  · exact exists_2282
  · exact exists_2283
  · exact exists_2284

private theorem block_2285_2334 (n : ℕ) (hlo : 2285 ≤ n) (hhi : n ≤ 2334) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_2285
  · exact exists_2286
  · exact exists_2287
  · exact exists_2288
  · exact exists_2289
  · exact exists_2290
  · exact exists_2291
  · exact exists_2292
  · exact exists_2293
  · exact exists_2294
  · exact exists_2295
  · exact exists_2296
  · exact exists_2297
  · exact exists_2298
  · exact exists_2299
  · exact exists_2300
  · exact exists_2301
  · exact exists_2302
  · exact exists_2303
  · exact exists_2304
  · exact exists_2305
  · exact exists_2306
  · exact exists_2307
  · exact exists_2308
  · exact exists_2309
  · exact exists_2310
  · exact exists_2311
  · exact exists_2312
  · exact exists_2313
  · exact exists_2314
  · exact exists_2315
  · exact exists_2316
  · exact exists_2317
  · exact exists_2318
  · exact exists_2319
  · exact exists_2320
  · exact exists_2321
  · exact exists_2322
  · exact exists_2323
  · exact exists_2324
  · exact exists_2325
  · exact exists_2326
  · exact exists_2327
  · exact exists_2328
  · exact exists_2329
  · exact exists_2330
  · exact exists_2331
  · exact exists_2332
  · exact exists_2333
  · exact exists_2334

private theorem block_2335_2384 (n : ℕ) (hlo : 2335 ≤ n) (hhi : n ≤ 2384) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_2335
  · exact exists_2336
  · exact exists_2337
  · exact exists_2338
  · exact exists_2339
  · exact exists_2340
  · exact exists_2341
  · exact exists_2342
  · exact exists_2343
  · exact exists_2344
  · exact exists_2345
  · exact exists_2346
  · exact exists_2347
  · exact exists_2348
  · exact exists_2349
  · exact exists_2350
  · exact exists_2351
  · exact exists_2352
  · exact exists_2353
  · exact exists_2354
  · exact exists_2355
  · exact exists_2356
  · exact exists_2357
  · exact exists_2358
  · exact exists_2359
  · exact exists_2360
  · exact exists_2361
  · exact exists_2362
  · exact exists_2363
  · exact exists_2364
  · exact exists_2365
  · exact exists_2366
  · exact exists_2367
  · exact exists_2368
  · exact exists_2369
  · exact exists_2370
  · exact exists_2371
  · exact exists_2372
  · exact exists_2373
  · exact exists_2374
  · exact exists_2375
  · exact exists_2376
  · exact exists_2377
  · exact exists_2378
  · exact exists_2379
  · exact exists_2380
  · exact exists_2381
  · exact exists_2382
  · exact exists_2383
  · exact exists_2384

private theorem block_2385_2434 (n : ℕ) (hlo : 2385 ≤ n) (hhi : n ≤ 2434) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_2385
  · exact exists_2386
  · exact exists_2387
  · exact exists_2388
  · exact exists_2389
  · exact exists_2390
  · exact exists_2391
  · exact exists_2392
  · exact exists_2393
  · exact exists_2394
  · exact exists_2395
  · exact exists_2396
  · exact exists_2397
  · exact exists_2398
  · exact exists_2399
  · exact exists_2400
  · exact exists_2401
  · exact exists_2402
  · exact exists_2403
  · exact exists_2404
  · exact exists_2405
  · exact exists_2406
  · exact exists_2407
  · exact exists_2408
  · exact exists_2409
  · exact exists_2410
  · exact exists_2411
  · exact exists_2412
  · exact exists_2413
  · exact exists_2414
  · exact exists_2415
  · exact exists_2416
  · exact exists_2417
  · exact exists_2418
  · exact exists_2419
  · exact exists_2420
  · exact exists_2421
  · exact exists_2422
  · exact exists_2423
  · exact exists_2424
  · exact exists_2425
  · exact exists_2426
  · exact exists_2427
  · exact exists_2428
  · exact exists_2429
  · exact exists_2430
  · exact exists_2431
  · exact exists_2432
  · exact exists_2433
  · exact exists_2434

private theorem block_2435_2468 (n : ℕ) (hlo : 2435 ≤ n) (hhi : n ≤ 2468) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_2435
  · exact exists_2436
  · exact exists_2437
  · exact exists_2438
  · exact exists_2439
  · exact exists_2440
  · exact exists_2441
  · exact exists_2442
  · exact exists_2443
  · exact exists_2444
  · exact exists_2445
  · exact exists_2446
  · exact exists_2447
  · exact exists_2448
  · exact exists_2449
  · exact exists_2450
  · exact exists_2451
  · exact exists_2452
  · exact exists_2453
  · exact exists_2454
  · exact exists_2455
  · exact exists_2456
  · exact exists_2457
  · exact exists_2458
  · exact exists_2459
  · exact exists_2460
  · exact exists_2461
  · exact exists_2462
  · exact exists_2463
  · exact exists_2464
  · exact exists_2465
  · exact exists_2466
  · exact exists_2467
  · exact exists_2468

private theorem exists_of_range (n : ℕ) (hn : 1234 < n) (hN : n ≤ 2468) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  rcases Nat.lt_or_ge n 1285 with h1285 | h1285
  · exact block_1235_1284 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1335 with h1335 | h1335
  · exact block_1285_1334 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1385 with h1385 | h1385
  · exact block_1335_1384 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1435 with h1435 | h1435
  · exact block_1385_1434 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1485 with h1485 | h1485
  · exact block_1435_1484 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1535 with h1535 | h1535
  · exact block_1485_1534 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1585 with h1585 | h1585
  · exact block_1535_1584 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1635 with h1635 | h1635
  · exact block_1585_1634 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1685 with h1685 | h1685
  · exact block_1635_1684 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1735 with h1735 | h1735
  · exact block_1685_1734 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1785 with h1785 | h1785
  · exact block_1735_1784 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1835 with h1835 | h1835
  · exact block_1785_1834 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1885 with h1885 | h1885
  · exact block_1835_1884 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1935 with h1935 | h1935
  · exact block_1885_1934 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1985 with h1985 | h1985
  · exact block_1935_1984 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2035 with h2035 | h2035
  · exact block_1985_2034 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2085 with h2085 | h2085
  · exact block_2035_2084 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2135 with h2135 | h2135
  · exact block_2085_2134 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2185 with h2185 | h2185
  · exact block_2135_2184 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2235 with h2235 | h2235
  · exact block_2185_2234 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2285 with h2285 | h2285
  · exact block_2235_2284 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2335 with h2335 | h2335
  · exact block_2285_2334 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2385 with h2385 | h2385
  · exact block_2335_2384 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2435 with h2435 | h2435
  · exact block_2385_2434 n (by omega) (by omega)
  exact block_2435_2468 n (by omega) hN

end Aux

theorem OMA.solution : OMA.R_oeis_a219052_R1_H2_R1_H2_R1.H1 := by
  intro n hn hN _
  exact Aux.exists_of_range n hn hN
