import OMAReductions.R_oeis_a269304_R4_H2_R1_H1_R1_H2_R1

/-! The step asks that every prime p in (303, 606] with p + 2 composite meets the orbit of 1
under the iteration `step`. There are exactly 40 such primes; for each of them the list `cand`
below holds explicit exponents i <= 14 and j <= 73 with step^[i] p = step^[j] 1, each checked by
kernel computation, and membership in `cand` is a kernel check over Fin 607. -/

namespace OMA.A269304H1

open OMA.S_oeis_a269304

def cand : List Nat :=
  [307, 313, 317, 331, 337, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 421, 433, 439, 443, 449, 457, 463, 467, 479, 487, 491, 499, 503, 509, 523, 541, 547, 557, 563, 571, 577, 587, 593, 601]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma cand_complete : ∀ p : Fin 607, 303 < p.val → p.val.Prime → ¬ (p.val + 2).Prime →
    p.val ∈ cand := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma k307 : (step^[1]) 307 = (step^[48]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k313 : (step^[0]) 313 = (step^[49]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k317 : (step^[8]) 317 = (step^[54]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k331 : (step^[6]) 331 = (step^[54]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k337 : (step^[6]) 337 = (step^[54]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k349 : (step^[3]) 349 = (step^[52]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k353 : (step^[2]) 353 = (step^[51]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k359 : (step^[1]) 359 = (step^[51]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k367 : (step^[3]) 367 = (step^[52]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k373 : (step^[2]) 373 = (step^[58]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k379 : (step^[1]) 379 = (step^[52]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k383 : (step^[1]) 383 = (step^[53]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k389 : (step^[5]) 389 = (step^[54]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k397 : (step^[2]) 397 = (step^[54]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k401 : (step^[3]) 401 = (step^[54]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k409 : (step^[3]) 409 = (step^[54]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k421 : (step^[0]) 421 = (step^[54]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k433 : (step^[0]) 433 = (step^[56]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k439 : (step^[11]) 439 = (step^[73]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k443 : (step^[2]) 443 = (step^[58]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k449 : (step^[1]) 449 = (step^[58]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k457 : (step^[13]) 457 = (step^[73]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k463 : (step^[0]) 463 = (step^[59]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k467 : (step^[14]) 467 = (step^[73]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k479 : (step^[1]) 479 = (step^[61]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k487 : (step^[11]) 487 = (step^[73]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k491 : (step^[10]) 491 = (step^[73]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k499 : (step^[11]) 499 = (step^[73]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k503 : (step^[10]) 503 = (step^[73]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k509 : (step^[9]) 509 = (step^[73]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k523 : (step^[6]) 523 = (step^[73]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k541 : (step^[0]) 541 = (step^[63]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k547 : (step^[0]) 547 = (step^[65]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k557 : (step^[1]) 557 = (step^[67]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k563 : (step^[3]) 563 = (step^[68]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k571 : (step^[1]) 571 = (step^[68]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k577 : (step^[0]) 577 = (step^[69]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k587 : (step^[3]) 587 = (step^[73]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k593 : (step^[1]) 593 = (step^[72]) 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k601 : (step^[4]) 601 = (step^[73]) 1 := by decide +kernel

end OMA.A269304H1

theorem OMA.solution : OMA.R_oeis_a269304_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp hnp
  have hm : p ∈ OMA.A269304H1.cand :=
    OMA.A269304H1.cand_complete ⟨p, by omega⟩ hlo hp hnp
  simp only [OMA.A269304H1.cand, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 48, OMA.A269304H1.k307⟩
  · exact ⟨0, 49, OMA.A269304H1.k313⟩
  · exact ⟨8, 54, OMA.A269304H1.k317⟩
  · exact ⟨6, 54, OMA.A269304H1.k331⟩
  · exact ⟨6, 54, OMA.A269304H1.k337⟩
  · exact ⟨3, 52, OMA.A269304H1.k349⟩
  · exact ⟨2, 51, OMA.A269304H1.k353⟩
  · exact ⟨1, 51, OMA.A269304H1.k359⟩
  · exact ⟨3, 52, OMA.A269304H1.k367⟩
  · exact ⟨2, 58, OMA.A269304H1.k373⟩
  · exact ⟨1, 52, OMA.A269304H1.k379⟩
  · exact ⟨1, 53, OMA.A269304H1.k383⟩
  · exact ⟨5, 54, OMA.A269304H1.k389⟩
  · exact ⟨2, 54, OMA.A269304H1.k397⟩
  · exact ⟨3, 54, OMA.A269304H1.k401⟩
  · exact ⟨3, 54, OMA.A269304H1.k409⟩
  · exact ⟨0, 54, OMA.A269304H1.k421⟩
  · exact ⟨0, 56, OMA.A269304H1.k433⟩
  · exact ⟨11, 73, OMA.A269304H1.k439⟩
  · exact ⟨2, 58, OMA.A269304H1.k443⟩
  · exact ⟨1, 58, OMA.A269304H1.k449⟩
  · exact ⟨13, 73, OMA.A269304H1.k457⟩
  · exact ⟨0, 59, OMA.A269304H1.k463⟩
  · exact ⟨14, 73, OMA.A269304H1.k467⟩
  · exact ⟨1, 61, OMA.A269304H1.k479⟩
  · exact ⟨11, 73, OMA.A269304H1.k487⟩
  · exact ⟨10, 73, OMA.A269304H1.k491⟩
  · exact ⟨11, 73, OMA.A269304H1.k499⟩
  · exact ⟨10, 73, OMA.A269304H1.k503⟩
  · exact ⟨9, 73, OMA.A269304H1.k509⟩
  · exact ⟨6, 73, OMA.A269304H1.k523⟩
  · exact ⟨0, 63, OMA.A269304H1.k541⟩
  · exact ⟨0, 65, OMA.A269304H1.k547⟩
  · exact ⟨1, 67, OMA.A269304H1.k557⟩
  · exact ⟨3, 68, OMA.A269304H1.k563⟩
  · exact ⟨1, 68, OMA.A269304H1.k571⟩
  · exact ⟨0, 69, OMA.A269304H1.k577⟩
  · exact ⟨3, 73, OMA.A269304H1.k587⟩
  · exact ⟨1, 72, OMA.A269304H1.k593⟩
  · exact ⟨4, 73, OMA.A269304H1.k601⟩
