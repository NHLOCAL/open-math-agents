import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1

open Finset

namespace H2Certificate

abbrev State := ℕ × ℕ × ℕ × Finset ℕ

def shape (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏ f ∈ U, f)-1

def nextState (k j c D : ℕ) (X U : Finset ℕ) : State :=
  let y := shape k j U
  (y,c-j,D*2^k,insert y (X \ U))

def passes (ds : List ℕ) (p : ℕ) : Prop :=
  2 ≤ p ∧ ∀ d ∈ ds, d ≤ 1 ∨ d = p ∨ p % d ≠ 0

theorem passes_of_prime {p : ℕ} (hp : p.Prime) (ds : List ℕ) : passes ds p := by
  refine ⟨hp.two_le, ?_⟩
  intro d _
  by_cases dv : p % d = 0
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero dv) with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr dv)

theorem lower_guards {k j u H : ℕ} (hk : 1 ≤ k) (hq : 2^k * 3^j * u - 1 ≤ H) :
    2*u ≤ H+1 ∧ 2*(3^j*u) ≤ H+1 := by
  have hk' : 2 ≤ 2^k := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hj : 1 ≤ 3^j := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (3:ℕ)) _)
  have hu : u ≤ 3^j*u := by simpa using Nat.mul_le_mul_right u hj
  have hr : 2*(3^j*u) ≤ (2^k*3^j)*u := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (3^j*u) hk'
  have hu' := Nat.mul_le_mul_left 2 hu
  omega

def evidence (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (children : Finset State) (ds : List ℕ) : Prop :=
  let K := 3^(c+1)*(∏ f∈X,f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬passes ds q ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ U∈X.powerset, ∀ j : Fin (c+2), let q:=shape 1 j U
    1≤j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬passes ds q) ∧
  (∀ U∈X.powerset, 2*(∏ f∈U,f) ≤ H+1 → ∀ j : Fin (c+1),
    2*(3^j.val*(∏ f∈U,f)) ≤ H+1 → ∀ k : Fin ((H+1).log2+1), let q:=shape k j U
    1≤k.val → z≤q → q≤H → j.val≠0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑ f∈U,cost f ∨ ¬passes ds q) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
     ((c:ℚ)*rate+∑ f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ U∈X.powerset, 2*(∏ f∈U,f) ≤ z+1 → ∀ j : Fin (c+1),
     2*(3^j.val*(∏ f∈U,f)) ≤ z+1 → ∀ k : Fin ((z+1).log2+1), let y:=shape k j U
     1 ≤ k.val → b<y → y<z → y∉({23,137,547}:Finset ℕ) →
     nextState k j c D X U ∈ children ∨ ¬passes ds y

instance (ds : List ℕ) (p : ℕ) : Decidable (passes ds p) := by
  unfold passes
  infer_instance

inductive Good : ℕ → State → Prop where
  | full {l b c D : ℕ} {X : Finset ℕ}
      (done : 2*(3^(c+1)*(∏ f∈X,f))≤D) : Good (l+1) (b,c,D,X)
  | node {l b c D : ℕ} {X : Finset ℕ} {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
      {children : Finset State} {ds : List ℕ}
      (ok : evidence b c D X z H e cost rate children ds)
      (each : ∀ s∈children, Good l s) : Good (l+1) (b,c,D,X)

abbrev s0 : State := (487,0,8796093022208,{47,67,73,103,127,487})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n0 : Good 39 s0 := by
  exact Good.full (by decide +kernel)

abbrev s1 : State := (751,0,17592186044416,{61,67,73,103,127,751})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n1 : Good 39 s1 := by
  exact Good.full (by decide +kernel)

abbrev s2 : State := (823,0,8796093022208,{47,61,67,73,127,823})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n2 : Good 39 s2 := by
  exact Good.full (by decide +kernel)

abbrev s3 : State := (2143,0,1125899906842624,{47,73,103,127,1951,2143})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n3 : Good 38 s3 := by
  exact Good.full (by decide +kernel)

abbrev s4 : State := (34303,0,38685626227668133590597632,{47,127,9343,13183,15607,16381,34303})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n4 : Good 33 s4 := by
  exact Good.full (by decide +kernel)

abbrev s5 : State := (50383,0,1208925819614629174706176,{127,9343,13183,15607,16381,50383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n5 : Good 33 s5 := by
  exact Good.full (by decide +kernel)

abbrev s6 : State := (131071,0,79228162514264337593543950336,{47,9343,13183,15607,16381,68071,131071})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n6 : Good 32 s6 := by
  exact Good.full (by decide +kernel)

abbrev s7 : State := (770047,0,166153499473114484112975882535043072,{9343,13183,16381,68071,499423,524287,770047})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n7 : Good 30 s7 := by
  exact Good.full (by decide +kernel)

abbrev s8 : State := (1048573,0,20282409603651670423947251286016,{47,9343,13183,16381,68071,499423,1048573})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n8 : Good 30 s8 := by
  exact Good.full (by decide +kernel)

abbrev s9 : State := (2178271,0,1298074214633706907132624082305024,{13183,16381,499423,524287,1756483,2178271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n9 : Good 29 s9 := by
  exact Good.full (by decide +kernel)

abbrev s10 : State := (33548287,0,340282366920938463463374607431768211456,{13183,499423,1756483,8713087,16777183,33548287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n10 : Good 27 s10 := by
  exact Good.full (by decide +kernel)

abbrev s11 : State := (63926143,0,21267647932558653966460912964485513216,{13183,16381,1756483,8713087,16777183,63926143})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n11 : Good 27 s11 := by
  exact Good.full (by decide +kernel)

abbrev s12 : State := (16777183,0,166153499473114484112975882535043072,{13183,16381,499423,1756483,8713087,16777183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n12 : Good 28 s12 := by
  refine Good.node (z := 63926144) (H := 19451211105) (e := 31)
    (cost := (fun _ => (1/9725605543:ℚ))) (rate := (1/9725605543:ℚ))
    (children := {s10,s11}) (ds := [3,5,7,11,13,17,19,31,67,71,149,233,457,467,1381,7247,25097]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n10
    · exact n11

abbrev s13 : State := (63926143,0,1361129467683753853853498429727072845824,{13183,524287,1756483,8713087,33548287,63926143})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n13 : Good 27 s13 := by
  refine Good.node (z := 63926144) (H := 5182691129) (e := 31)
    (cost := (fun _ => (3/7774036685:ℚ))) (rate := (3/7774036685:ℚ))
    (children := ∅) (ds := [3,5,7,17,59,67,71,149,233,397,467,1483]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s14 : State := (33548287,0,10633823966279326983230456482242756608,{13183,499423,524287,1756483,8713087,33548287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n14 : Good 28 s14 := by
  refine Good.node (z := 63926144) (H := 2862209222) (e := 31)
    (cost := (fun _ => (3/4293313828:ℚ))) (rate := (3/4293313828:ℚ))
    (children := {s13}) (ds := [3,5,7,13,31,67,71,149,233,397,1483]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n13

abbrev s15 : State := (8713087,0,5192296858534827628530496329220096,{13183,16381,499423,524287,1756483,8713087})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n15 : Good 29 s15 := by
  refine Good.node (z := 33548288) (H := 1544501104) (e := 31)
    (cost := (fun f => if f=499423 then (197/6296724986:ℚ) else (11/8494756059:ℚ))) (rate := (11/8494756059:ℚ))
    (children := {s12,s14}) (ds := [3,5,7,17,31,67,71,149,233,1381]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n12
    · exact n14

abbrev s16 : State := (33548287,0,2658455991569831745807614120560689152,{13183,68071,499423,1756483,16777183,33548287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n16 : Good 28 s16 := by
  refine Good.node (z := 33548288) (H := 1109838960) (e := 31)
    (cost := (fun f => if f=68071 then (73/5088443316:ℚ) else if f=499423 then (115/3675753163:ℚ) else (18/9988550623:ℚ))) (rate := (18/9988550623:ℚ))
    (children := ∅) (ds := [3,5,7,19,31,67,71,79,233,397,1483]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s17 : State := (16777183,0,1298074214633706907132624082305024,{13183,16381,68071,499423,1756483,16777183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n17 : Good 29 s17 := by
  refine Good.node (z := 33548288) (H := 833952265) (e := 31)
    (cost := (fun f => if f=68071 then (143/9967772526:ℚ) else if f=499423 then (233/7447395542:ℚ) else (15/6254641976:ℚ))) (rate := (15/6254641976:ℚ))
    (children := {s16}) (ds := [3,5,7,19,31,67,71,79,233,1381]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n16

abbrev s18 : State := (1756483,0,40564819207303340847894502572032,{13183,16381,68071,499423,524287,1756483})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n18 : Good 30 s18 := by
  refine Good.node (z := 16777184) (H := 557054368) (e := 31)
    (cost := (fun f => if f=16381 then (447/7498041920:ℚ) else if f=68071 then (46/3206416329:ℚ) else if f=499423 then (94/3004528673:ℚ) else (7/1949690263:ℚ))) (rate := (7/1949690263:ℚ))
    (children := {s9,s15,s17}) (ds := [3,5,7,31,47,67,71,79,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n9
    · exact n15
    · exact n17

abbrev s19 : State := (2478403,0,1298074214633706907132624082305024,{9343,16381,499423,524287,2178271,2478403})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n19 : Good 29 s19 := by
  exact Good.full (by decide +kernel)

abbrev s20 : State := (3079627,0,1298074214633706907132624082305024,{9343,13183,499423,524287,2178271,3079627})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n20 : Good 29 s20 := by
  exact Good.full (by decide +kernel)

abbrev s21 : State := (2178271,0,324518553658426726783156020576256,{47,9343,13183,16381,499423,524287,2178271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n21 : Good 30 s21 := by
  refine Good.node (z := 3079628) (H := 379630552) (e := 31)
    (cost := (fun f => if f=9343 then (49/7500709763:ℚ) else if f=16381 then (225/3774182173:ℚ) else if f=499423 then (277/8853770664:ℚ) else if f=524287 then (1151/9655268239:ℚ) else (13/2467598565:ℚ))) (rate := (13/2467598565:ℚ))
    (children := {s19,s20}) (ds := [3,5,7,11,17,19,31,43,47,223,233,2111,3659]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n19
    · exact n20

abbrev s22 : State := (16777183,0,166153499473114484112975882535043072,{9343,16381,499423,2478403,8713087,16777183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n22 : Good 28 s22 := by
  refine Good.node (z := 16777184) (H := 584881420) (e := 31)
    (cost := (fun f => if f=9343 then (41/6276104116:ℚ) else if f=16381 then (547/9175456218:ℚ) else if f=499423 then (263/8406287670:ℚ) else (28/8188339865:ℚ))) (rate := (28/8188339865:ℚ))
    (children := ∅) (ds := [3,5,7,13,17,19,31,149,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s23 : State := (8713087,0,5192296858534827628530496329220096,{9343,16381,499423,524287,2478403,8713087})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n23 : Good 29 s23 := by
  refine Good.node (z := 16777184) (H := 433689756) (e := 31)
    (cost := (fun f => if f=9343 then (45/6888406952:ℚ) else if f=16381 then (509/8538038785:ℚ) else if f=499423 then (312/9972478151:ℚ) else (37/8023260377:ℚ))) (rate := (37/8023260377:ℚ))
    (children := {s22}) (ds := [3,5,7,13,17,19,31,149,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n22

abbrev s24 : State := (2478403,0,40564819207303340847894502572032,{9343,16381,68071,499423,524287,2478403})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n24 : Good 30 s24 := by
  refine Good.node (z := 8713088) (H := 289561800) (e := 31)
    (cost := (fun f => if f=16381 then (111/1861929872:ℚ) else if f=68071 then (37/2579074010:ℚ) else if f=499423 then (219/6999912539:ℚ) else if f=524287 then (292/2449468571:ℚ) else (49/7094264069:ℚ))) (rate := (49/7094264069:ℚ))
    (children := {s23}) (ds := [3,5,7,13,19,31,47,79,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n23

abbrev s25 : State := (8713087,0,5192296858534827628530496329220096,{9343,13183,499423,524287,3079627,8713087})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n25 : Good 29 s25 := by
  refine Good.node (z := 8713088) (H := 323257914) (e := 31)
    (cost := (fun f => if f=9343 then (40/6123028413:ℚ) else if f=499423 then (261/8342361515:ℚ) else if f=524287 then (719/6031396926:ℚ) else (61/9859366346:ℚ))) (rate := (61/9859366346:ℚ))
    (children := ∅) (ds := [3,5,7,17,19,31,127,149,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s26 : State := (3079627,0,40564819207303340847894502572032,{9343,13183,68071,499423,524287,3079627})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n26 : Good 30 s26 := by
  refine Good.node (z := 8713088) (H := 235782134) (e := 31)
    (cost := (fun f => if f=68071 then (130/9061611369:ℚ) else if f=499423 then (268/8566103021:ℚ) else if f=524287 then (1183/9923703147:ℚ) else (66/7780810303:ℚ))) (rate := (66/7780810303:ℚ))
    (children := {s25}) (ds := [3,5,7,17,19,31,47,79,127,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n25

abbrev s27 : State := (524287,0,10141204801825835211973625643008,{47,9343,13183,16381,68071,499423,524287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n27 : Good 31 s27 := by
  refine Good.node (z := 3079628) (H := 146894893) (e := 31)
    (cost := (fun f => if f=16381 then (538/9024488909:ℚ) else if f=68071 then (1238/5393400231:ℚ) else if f=499423 then (239/7639173954:ℚ) else if f=524287 then (1184/9932091737:ℚ) else (112/8226113897:ℚ))) (rate := (112/8226113897:ℚ))
    (children := {s7,s8,s18,s21,s24,s26}) (ds := [3,5,7,17,19,29,31,43,47,131,233,331,2111,3659]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n7
    · exact n8
    · exact n18
    · exact n21
    · exact n24
    · exact n26

abbrev s28 : State := (770047,0,316912650057057350374175801344,{9343,13183,16381,68071,499423,770047})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n28 : Good 31 s28 := by
  refine Good.node (z := 770048) (H := 73661387) (e := 31)
    (cost := (fun f => if f=16381 then (429/7196107313:ℚ) else if f=68071 then (5300/5772415499:ℚ) else if f=499423 then (237/7575247753:ℚ) else (148/5450942513:ℚ))) (rate := (148/5450942513:ℚ))
    (children := ∅) (ds := [3,5,7,19,29,31,47,233,271,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s29 : State := (499423,0,19342813113834066795298816,{47,9343,13183,16381,68071,499423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n29 : Good 32 s29 := by
  refine Good.node (z := 770048) (H := 37648024) (e := 31)
    (cost := (fun f => if f=47 then (6053/5576150050:ℚ) else if f=16381 then (467/7833524778:ℚ) else if f=68071 then (6324/6887689739:ℚ) else (530/9976726031:ℚ))) (rate := (530/9976726031:ℚ))
    (children := {s27,s28}) (ds := [3,5,7,19,29,31,47,131,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n27
    · exact n28

abbrev s30 : State := (306151423,0,22300745198530623141535718272648361505980416,{13183,15607,770047,1048573,2178271,33548287,306151423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n30 : Good 27 s30 := by
  refine Good.node (z := 306151424) (H := 16437093429) (e := 31)
    (cost := (fun f => if f=1048573 then (9/9663648758:ℚ) else if f=2178271 then (4/8922198011:ℚ) else (1/8218546659:ℚ))) (rate := (1/8218546659:ℚ))
    (children := ∅) (ds := [3,5,7,13,17,41,71,89,233,367,577,1483,20047,25097]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s31 : State := (33548287,0,680564733841876926926749214863536422912,{9343,13183,15607,770047,1048573,2178271,33548287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n31 : Good 28 s31 := by
  refine Good.node (z := 306151424) (H := 11045797851) (e := 31)
    (cost := (fun f => if f=9343 then (9/5869222754:ℚ) else if f=1048573 then (5/5368693754:ℚ) else if f=2178271 then (4/8922197995:ℚ) else (1/5522898888:ℚ))) (rate := (1/5522898888:ℚ))
    (children := {s30}) (ds := [3,5,7,13,31,71,89,223,233,367,397,577,593,1483,3917,6529,20047,25097]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n30

abbrev s32 : State := (2178271,0,332306998946228968225951765070086144,{9343,13183,15607,16381,770047,1048573,2178271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n32 : Good 29 s32 := by
  refine Good.node (z := 33548288) (H := 2766160027) (e := 31)
    (cost := (fun f => if f=9343 then (30/4592271329:ℚ) else if f=1048573 then (9/9663648682:ℚ) else (6/8298480023:ℚ))) (rate := (6/8298480023:ℚ))
    (children := {s31}) (ds := [3,5,7,11,13,19,29,31,47,59,71,89,223,233,367,593,1381,7247,20047]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n31

abbrev s33 : State := (1048573,0,10384593717069655257060992658440192,{9343,13183,15607,16381,68071,770047,1048573})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n33 : Good 30 s33 := by
  refine Good.node (z := 2178272) (H := 220509028) (e := 31)
    (cost := (fun f => if f=16381 then (433/7263203917:ℚ) else if f=68071 then (470/2047575209:ℚ) else (85/9371633593:ℚ))) (rate := (85/9371633593:ℚ))
    (children := {s32}) (ds := [3,5,7,13,19,29,31,47,59,233,271,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n32

abbrev s34 : State := (770047,0,5192296858534827628530496329220096,{9343,13183,15607,16381,68071,524287,770047})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n34 : Good 31 s34 := by
  refine Good.node (z := 1048574) (H := 75730380) (e := 31)
    (cost := (fun f => if f=16381 then (577/9678680493:ℚ) else if f=68071 then (3781/4118019434:ℚ) else if f=524287 then (485/4068466634:ℚ) else (231/8746858721:ℚ))) (rate := (231/8746858721:ℚ))
    (children := {s33}) (ds := [3,5,7,19,29,31,47,59,233,271,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n33

abbrev s35 : State := (1756483,0,2535301200456458802993406410752,{13183,15607,16381,68071,1048573,1756483})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n35 : Good 30 s35 := by
  refine Good.node (z := 1756484) (H := 81423477) (e := 31)
    (cost := (fun f => if f=16381 then (377/6323851899:ℚ) else if f=68071 then (4058/4419709829:ℚ) else (239/9730105277:ℚ))) (rate := (239/9730105277:ℚ))
    (children := ∅) (ds := [3,5,7,31,47,59,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s36 : State := (2178271,0,20282409603651670423947251286016,{47,9343,13183,15607,16381,1048573,2178271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n36 : Good 30 s36 := by
  refine Good.node (z := 2178272) (H := 82188509) (e := 31)
    (cost := (fun f => if f=47 then (7727/9873028198:ℚ) else if f=16381 then (357/5988369038:ℚ) else (31/1273921863:ℚ))) (rate := (31/1273921863:ℚ))
    (children := ∅) (ds := [3,5,7,11,19,31,47,59,223,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s37 : State := (1048573,0,633825300114114700748351602688,{47,9343,13183,15607,16381,68071,1048573})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n37 : Good 31 s37 := by
  refine Good.node (z := 2178272) (H := 61197281) (e := 31)
    (cost := (fun f => if f=47 then (2208/2851643267:ℚ) else if f=16381 then (170/2851604309:ℚ) else if f=68071 then (1385/6033812049:ℚ) else (302/9240789201:ℚ))) (rate := (302/9240789201:ℚ))
    (children := {s35,s36}) (ds := [3,5,7,19,29,31,47,59,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n35
    · exact n36

abbrev s38 : State := (524287,0,316912650057057350374175801344,{47,9343,13183,15607,16381,68071,524287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n38 : Good 32 s38 := by
  refine Good.node (z := 1048574) (H := 39983427) (e := 31)
    (cost := (fun f => if f=47 then (4941/4538778467:ℚ) else if f=16381 then (257/4310954741:ℚ) else if f=68071 then (1726/1879847009:ℚ) else if f=524287 then (997/8363425209:ℚ) else (413/8256577383:ℚ))) (rate := (413/8256577383:ℚ))
    (children := {s34,s37}) (ds := [3,5,7,19,29,31,47,59,131,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n34
    · exact n37

abbrev s39 : State := (68071,0,604462909807314587353088,{47,9343,13183,15607,16381,68071})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n39 : Good 33 s39 := by
  refine Good.node (z := 524288) (H := 21466215) (e := 31)
    (cost := (fun f => if f=47 then (1/385023:ℚ) else if f=68071 then (3265/3556025774:ℚ) else (716/7684904567:ℚ))) (rate := (716/7684904567:ℚ))
    (children := {s6,s29,s38}) (ds := [3,5,7,11,19,29,31,41,47,59,109,131,233,263,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n6
    · exact n29
    · exact n38

abbrev s40 : State := (1048573,0,174224571863520493293247799005065324265472,{9343,13183,16381,131071,272287,499423,770047,1048573})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n40 : Good 28 s40 := by
  refine Good.node (z := 1048574) (H := 63661865) (e := 31)
    (cost := (fun f => if f=16381 then (471/7900621300:ℚ) else if f=131071 then (4115/8629710522:ℚ) else (259/8244211309:ℚ))) (rate := (259/8244211309:ℚ))
    (children := ∅) (ds := [3,5,7,19,29,31,47,179,233,271,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s41 : State := (770047,0,87112285931760246646623899502532662132736,{9343,13183,16381,131071,272287,499423,524287,770047})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n41 : Good 29 s41 := by
  refine Good.node (z := 1048574) (H := 42273866) (e := 31)
    (cost := (fun f => if f=16381 then (201/3371602732:ℚ) else if f=131071 then (4519/9476953053:ℚ) else if f=524287 then (1138/9546216541:ℚ) else (223/4713535938:ℚ))) (rate := (223/4713535938:ℚ))
    (children := {s40}) (ds := [3,5,7,13,19,29,31,47,179,233,271,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n40

abbrev s42 : State := (524287,0,5316911983139663491615228241121378304,{47,9343,13183,16381,131071,272287,499423,524287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n42 : Good 30 s42 := by
  refine Good.node (z := 770048) (H := 29004775) (e := 31)
    (cost := (fun f => if f=47 then (9612/8985819103:ℚ) else if f=131071 then (2258/4735330825:ℚ) else if f=524287 then (16552/8677981869:ℚ) else (344/4988821059:ℚ))) (rate := (344/4988821059:ℚ))
    (children := {s41}) (ds := [3,5,7,13,19,29,31,47,179,227,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n41

abbrev s43 : State := (499423,0,10141204801825835211973625643008,{47,9343,13183,16381,131071,272287,499423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n43 : Good 31 s43 := by
  refine Good.node (z := 524288) (H := 18198090) (e := 31)
    (cost := (fun f => if f=47 then (24314/9361449217:ℚ) else if f=131071 then (2405/5043609663:ℚ) else (1042/9481204293:ℚ))) (rate := (1042/9481204293:ℚ))
    (children := {s42}) (ds := [3,5,7,13,19,29,31,47,179,227,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n42

abbrev s44 : State := (524287,0,166153499473114484112975882535043072,{47,9343,13183,15607,16381,131071,272287,524287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n44 : Good 31 s44 := by
  refine Good.node (z := 524288) (H := 19545412) (e := 31)
    (cost := (fun f => if f=47 then (9865/3798251894:ℚ) else if f=131071 then (3724/7809730725:ℚ) else if f=524287 then (9244/4846499781:ℚ) else (335/3273856318:ℚ))) (rate := (335/3273856318:ℚ))
    (children := ∅) (ds := [3,5,7,13,19,29,31,47,59,179,227,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s45 : State := (272287,0,316912650057057350374175801344,{47,9343,13183,15607,16381,131071,272287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n45 : Good 32 s45 := by
  refine Good.node (z := 524288) (H := 13669886) (e := 31)
    (cost := (fun f => if f=47 then (25972/9999817355:ℚ) else if f=131071 then (3702/7763593741:ℚ) else (40/273397699:ℚ))) (rate := (40/273397699:ℚ))
    (children := {s43,s44}) (ds := [3,5,7,13,19,29,31,47,59,179,227,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n43
    · exact n44

abbrev s46 : State := (524287,0,166153499473114484112975882535043072,{47,67,127,9343,13183,16381,131071,499423,524287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n46 : Good 31 s46 := by
  refine Good.node (z := 524288) (H := 16645718) (e := 31)
    (cost := (fun f => if f=47 then (19317/7437489286:ℚ) else if f=67 then (13221/8949167626:ℚ) else if f=127 then (1228/2573695589:ℚ) else if f=131071 then (3618/7587434417:ℚ) else if f=524287 then (15119/7926680031:ℚ) else (1139/9479735790:ℚ))) (rate := (1139/9479735790:ℚ))
    (children := ∅) (ds := [3,5,7,13,17,29,31,41,47,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s47 : State := (499423,0,316912650057057350374175801344,{47,67,127,9343,13183,16381,131071,499423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n47 : Good 32 s47 := by
  refine Good.node (z := 524288) (H := 12349300) (e := 31)
    (cost := (fun f => if f=47 then (13177/5073448070:ℚ) else if f=67 then (12104/8431654949:ℚ) else if f=127 then (3063/7035986332:ℚ) else if f=131071 then (4768/9999139679:ℚ) else (916/5655978911:ℚ))) (rate := (916/5655978911:ℚ))
    (children := {s46}) (ds := [3,5,7,13,17,19,29,31,41,47,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n46

abbrev s48 : State := (131071,0,9903520314283042199192993792,{47,67,127,9343,13183,15607,16381,131071})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n48 : Good 33 s48 := by
  refine Good.node (z := 499424) (H := 10239400) (e := 19)
    (cost := (fun f => if f=47 then (18713/7204935394:ℚ) else if f=67 then (62/44217141:ℚ) else if f=127 then (1186/2950527883:ℚ) else if f=131071 then (308/645917577:ℚ) else (1654/8467982913:ℚ))) (rate := (1654/8467982913:ℚ))
    (children := {s45,s47}) (ds := [3,5,7,11,13,17,19,29,41,59,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n45
    · exact n47

abbrev s49 : State := (272287,0,2417851639229258349412352,{47,9343,13183,15607,16381,272287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n49 : Good 33 s49 := by
  refine Good.node (z := 272288) (H := 6379090) (e := 19)
    (cost := (fun f => if f=47 then (18539/7137941393:ℚ) else if f=15607 then (9130/2279861429:ℚ) else (3051/9731300243:ℚ))) (rate := (3051/9731300243:ℚ))
    (children := ∅) (ds := [3,5,19,29,227,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s50 : State := (16381,0,75557863725914323419136,{47,67,127,9343,13183,15607,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n50 : Good 34 s50 := by
  refine Good.node (z := 272288) (H := 5685124) (e := 19)
    (cost := (fun f => if f=47 then (17141/6599679238:ℚ) else if f=67 then (12449/9993579894:ℚ) else if f=15607 then (13037/3255482304:ℚ) else (2013/5722076296:ℚ))) (rate := (2013/5722076296:ℚ))
    (children := {s4,s5,s39,s48,s49}) (ds := [3,5,7,11,17,19,29,41,43,181,233,263,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact n4
    · exact n5
    · exact n39
    · exact n48
    · exact n49

abbrev s51 : State := (34303,0,19342813113834066795298816,{47,127,8191,9343,13183,15607,34303})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n51 : Good 34 s51 := by
  refine Good.node (z := 34304) (H := 2146738) (e := 17)
    (cost := (fun f => if f=47 then (9820/3780925859:ℚ) else if f=8191 then (10842/1420898309:ℚ) else if f=15607 then (34142/8525632959:ℚ) else if f=34303 then (64836/8896212389:ℚ) else (5525/5930360887:ℚ))) (rate := (5525/5930360887:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,29,41,43,263,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s52 : State := (15607,0,37778931862957161709568,{47,67,127,8191,9343,13183,15607})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n52 : Good 35 s52 := by
  refine Good.node (z := 34304) (H := 1368327) (e := 17)
    (cost := (fun f => if f=47 then (6355/2446821164:ℚ) else if f=67 then (163913/4418203321:ℚ) else if f=8191 then (71871/9419053889:ℚ) else if f=15607 then (5691/1421105296:ℚ) else (7804/5339208027:ℚ))) (rate := (7804/5339208027:ℚ))
    (children := {s50,s51}) (ds := [3,5,7,11,17,41,43,263,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n50
    · exact n51

abbrev s53 : State := (34303,0,4835703278458516698824704,{47,127,1951,9343,13183,16381,34303})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n53 : Good 34 s53 := by
  refine Good.node (z := 34304) (H := 2026990) (e := 17)
    (cost := (fun f => if f=47 then (25335/9754557679:ℚ) else if f=1951 then (46294/5780407713:ℚ) else if f=34303 then (49921/6849710328:ℚ) else (5917/5996846930:ℚ))) (rate := (5917/5996846930:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,29,41,43,149,263,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s54 : State := (16381,0,9444732965739290427392,{47,67,127,1951,9343,13183,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n54 : Good 35 s54 := by
  refine Good.node (z := 34304) (H := 1318673) (e := 17)
    (cost := (fun f => if f=47 then (22378/8616044677:ℚ) else if f=67 then (278051/7494743258:ℚ) else if f=1951 then (78243/9769655690:ℚ) else (14401/9495097713:ℚ))) (rate := (14401/9495097713:ℚ))
    (children := {s53}) (ds := [3,5,7,11,17,19,41,43,149,181,263,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n53

abbrev s55 : State := (13183,0,4722366482869645213696,{47,67,127,1951,8191,9343,13183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n55 : Good 36 s55 := by
  refine Good.node (z := 16382) (H := 761485) (e := 17)
    (cost := (fun f => if f=67 then (221600/3800661599:ℚ) else if f=1951 then (75703/9452503671:ℚ) else if f=8191 then (47157/6180160634:ℚ) else (25502/9709682445:ℚ))) (rate := (25502/9709682445:ℚ))
    (children := {s52,s54}) (ds := [3,5,7,11,17,41,43,149,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n52
    · exact n54

abbrev s56 : State := (274423,0,1267650600228229401496703205376,{47,9343,15607,16381,52321,131071,274423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n56 : Good 30 s56 := by
  exact Good.full (by decide +kernel)

abbrev s57 : State := (499423,0,5070602400912917605986812821504,{47,9343,16381,34303,52321,131071,499423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n57 : Good 30 s57 := by
  exact Good.full (by decide +kernel)

abbrev s58 : State := (524287,0,83076749736557242056487941267521536,{47,9343,15607,16381,34303,52321,131071,524287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n58 : Good 30 s58 := by
  exact Good.full (by decide +kernel)

abbrev s59 : State := (770047,0,2596148429267413814265248164610048,{9343,15607,16381,34303,52321,131071,770047})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n59 : Good 30 s59 := by
  exact Good.full (by decide +kernel)

abbrev s60 : State := (1756483,0,20282409603651670423947251286016,{15607,16381,34303,131071,1674271,1756483})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n60 : Good 29 s60 := by
  exact Good.full (by decide +kernel)

abbrev s61 : State := (4194271,0,649037107316853453566312041152512,{9343,15607,34303,1674271,3079627,4194271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n61 : Good 28 s61 := by
  exact Good.full (by decide +kernel)

abbrev s62 : State := (3079627,0,20282409603651670423947251286016,{9343,15607,34303,131071,1674271,3079627})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n62 : Good 29 s62 := by
  refine Good.node (z := 4194272) (H := 618604665) (e := 31)
    (cost := (fun f => if f=9343 then (54/8266088387:ℚ) else if f=131071 then (86/2885659047:ℚ) else (27/8351162962:ℚ))) (rate := (27/8351162962:ℚ))
    (children := {s61}) (ds := [3,5,7,17,19,31,41,47,59,71,83,127,233,2609]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n61

abbrev s63 : State := (4194271,0,162259276829213363391578010288128,{47,9343,15607,16381,34303,1674271,4194271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n63 : Good 29 s63 := by
  refine Good.node (z := 4194272) (H := 443640901) (e := 31)
    (cost := (fun f => if f=9343 then (63/9643769764:ℚ) else if f=16381 then (596/9997389227:ℚ) else if f=4194271 then (348/5838424879:ℚ) else (12/2661845387:ℚ))) (rate := (12/2661845387:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,23,31,41,43,47,59,71,83,233,503,1367,2111,2609,3659]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s64 : State := (1674271,0,5070602400912917605986812821504,{47,9343,15607,16381,34303,131071,1674271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n64 : Good 30 s64 := by
  refine Good.node (z := 4194272) (H := 226165906) (e := 31)
    (cost := (fun f => if f=16381 then (553/9276101067:ℚ) else if f=131071 then (279/9361614811:ℚ) else (1/113082952:ℚ))) (rate := (1/113082952:ℚ))
    (children := {s60,s62,s63}) (ds := [3,5,7,11,17,19,23,31,41,43,47,59,71,83,233,503,2111,2609,3659]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n60
    · exact n62
    · exact n63

abbrev s65 : State := (33548287,0,5316911983139663491615228241121378304,{15607,34303,1756483,4194271,6697087,33548287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n65 : Good 27 s65 := by
  refine Good.node (z := 33548288) (H := 1033300599) (e := 31)
    (cost := (fun f => if f=4194271 then (221/3707735342:ℚ) else if f=6697087 then (71/7607890758:ℚ) else (17/8783055079:ℚ))) (rate := (17/8783055079:ℚ))
    (children := ∅) (ds := [3,5,7,31,67,233,397,2609]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s66 : State := (6697087,0,2596148429267413814265248164610048,{15607,16381,34303,1756483,4194271,6697087})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n66 : Good 28 s66 := by
  refine Good.node (z := 33548288) (H := 789982786) (e := 31)
    (cost := (fun f => if f=4194271 then (566/9495828975:ℚ) else if f=6697087 then (17/1821607644:ℚ) else (25/9874784811:ℚ))) (rate := (25/9874784811:ℚ))
    (children := {s65}) (ds := [3,5,7,13,31,47,59,67,233,1381,2609]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n65

abbrev s67 : State := (4194271,0,20282409603651670423947251286016,{15607,16381,34303,52321,1756483,4194271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n67 : Good 29 s67 := by
  refine Good.node (z := 6697088) (H := 362445372) (e := 31)
    (cost := (fun f => if f=16381 then (533/8940618217:ℚ) else if f=52321 then (320/4286135997:ℚ) else if f=4194271 then (515/8640197742:ℚ) else (37/6705239296:ℚ))) (rate := (37/6705239296:ℚ))
    (children := {s66}) (ds := [3,5,7,31,47,59,67,83,233,2609]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n66

abbrev s68 : State := (1756483,0,633825300114114700748351602688,{15607,16381,34303,52321,131071,1756483})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n68 : Good 30 s68 := by
  refine Good.node (z := 4194272) (H := 194429978) (e := 31)
    (cost := (fun f => if f=16381 then (401/6726431330:ℚ) else if f=52321 then (1/3348543:ℚ) else if f=131071 then (246/8254327049:ℚ) else (98/9527068801:ℚ))) (rate := (98/9527068801:ℚ))
    (children := {s67}) (ds := [3,5,7,31,47,59,71,83,233,2609]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n67

abbrev s69 : State := (4194271,0,20282409603651670423947251286016,{9343,15607,34303,52321,3079627,4194271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n69 : Good 29 s69 := by
  refine Good.node (z := 4194272) (H := 192119904) (e := 31)
    (cost := (fun f => if f=52321 then (1559/5220378536:ℚ) else if f=4194271 then (1/16777083:ℚ) else (83/7972975973:ℚ))) (rate := (83/7972975973:ℚ))
    (children := ∅) (ds := [3,5,7,17,19,31,47,59,83,127,233,2609]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s70 : State := (3079627,0,633825300114114700748351602688,{9343,15607,34303,52321,131071,3079627})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n70 : Good 30 s70 := by
  refine Good.node (z := 4194272) (H := 131764710) (e := 31)
    (cost := (fun f => if f=52321 then (2457/8227370149:ℚ) else if f=131071 then (260/8724085479:ℚ) else (149/9816470713:ℚ))) (rate := (149/9816470713:ℚ))
    (children := {s69}) (ds := [3,5,7,17,19,31,47,59,71,83,127,233,2609]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n69

abbrev s71 : State := (131071,0,158456325028528675187087900672,{47,9343,15607,16381,34303,52321,131071})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n71 : Good 31 s71 := by
  refine Good.node (z := 3079628) (H := 101509460) (e := 31)
    (cost := (fun f => if f=16381 then (436/7313526339:ℚ) else if f=52321 then (2571/8609104051:ℚ) else if f=131071 then (4768/9999139679:ℚ) else (191/9694153324:ℚ))) (rate := (191/9694153324:ℚ))
    (children := {s56,s57,s58,s59,s64,s68,s70}) (ds := [3,5,7,11,13,17,19,23,31,43,47,59,83,89,233,331,503,2111,2609,3659]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n56
    · exact n57
    · exact n58
    · exact n59
    · exact n64
    · exact n68
    · exact n70

abbrev s72 : State := (770047,0,2658455991569831745807614120560689152,{9343,16381,52321,274423,499423,524287,770047})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n72 : Good 28 s72 := by
  exact Good.full (by decide +kernel)

abbrev s73 : State := (1674271,0,10384593717069655257060992658440192,{47,9343,16381,274423,499423,1048573,1674271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n73 : Good 27 s73 := by
  exact Good.full (by decide +kernel)

abbrev s74 : State := (1756483,0,1298074214633706907132624082305024,{16381,52321,274423,499423,1048573,1756483})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n74 : Good 27 s74 := by
  exact Good.full (by decide +kernel)

abbrev s75 : State := (2195383,0,2596148429267413814265248164610048,{47,9343,16381,52321,499423,1048573,2195383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n75 : Good 27 s75 := by
  exact Good.full (by decide +kernel)

abbrev s76 : State := (3079627,0,1298074214633706907132624082305024,{9343,52321,274423,499423,1048573,3079627})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n76 : Good 27 s76 := by
  exact Good.full (by decide +kernel)

abbrev s77 : State := (2147477503,0,23384026197294446691258957323460528314494920687616,{47,274423,33548287,63926143,214306783,306151423,2147477503})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n77 : Good 22 s77 := by
  refine Good.node (z := 2147477504) (H := 42954066930) (e := 31)
    (cost := (fun f => if f=47 then (6675656436425480460259230944997005338138825640049906454490262683067605735634169/63657374423471274632952874499584947750982704851068107270989080962808052290969013002960896:ℚ) else if f=63926143 then (15559306872299204556089647623856885213123125058148953865197055315386004273860901/63657374423471274632952874499584947750982704851068107270989080962808052290969013002960896:ℚ) else if f=214306783 then (98749515643730429331031859829898464749352222558033591441735249190660539257101/1354412221775984566658571797863509526616653294703576750446576190698043665765298148999168:ℚ) else (987991427501696260942097952655448825928415747365853434752341031483631627522035/21219124807823758210984291499861649250327568283689369090329693654269350763656337667653632:ℚ))) (rate := (987991427501696260942097952655448825928415747365853434752341031483631627522035/21219124807823758210984291499861649250327568283689369090329693654269350763656337667653632:ℚ))
    (children := ∅) (ds := [3,5,7,17,19,23,29,41,193]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s78 : State := (306151423,0,11417981541647679048466287755595961091061972992,{47,274423,1048573,33548287,63926143,214306783,306151423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n78 : Good 23 s78 := by
  refine Good.node (z := 2147477504) (H := 36345160910) (e := 31)
    (cost := (fun f => if f=63926143 then (2/8182546295:ℚ) else (1/10000000000:ℚ))) (rate := (1/10000000000:ℚ))
    (children := {s77}) (ds := [3,5,7,11,17,19,23,41,61,181,193,233,1171,1483]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n77

abbrev s79 : State := (214306783,0,348449143727040986586495598010130648530944,{47,9343,274423,1048573,33548287,63926143,214306783})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n79 : Good 24 s79 := by
  refine Good.node (z := 306151424) (H := 17480030500) (e := 31)
    (cost := (fun f => if f=9343 then (2/7256647865:ℚ) else if f=1048573 then (5/5368693754:ℚ) else if f=63926143 then (1/4091273146:ℚ) else (1/8740015191:ℚ))) (rate := (1/8740015191:ℚ))
    (children := {s78}) (ds := [3,5,7,17,19,23,61,181,193,233,1129,1171,1483]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n78

abbrev s80 : State := (63926143,0,10889035741470030830827987437816582766592,{47,9343,274423,1048573,6697087,33548287,63926143})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n80 : Good 25 s80 := by
  refine Good.node (z := 214306784) (H := 10037317809) (e := 31)
    (cost := (fun f => if f=9343 then (65/9949921214:ℚ) else if f=1048573 then (8/8589909995:ℚ) else if f=63926143 then (1/4091273109:ℚ) else (1/5018658870:ℚ))) (rate := (1/5018658870:ℚ))
    (children := {s79}) (ds := [3,5,7,11,13,17,31,61,83,193,233,397,1171,1483]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n79

abbrev s81 : State := (33548287,0,85070591730234615865843651857942052864,{47,9343,274423,499423,1048573,6697087,33548287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n81 : Good 26 s81 := by
  refine Good.node (z := 63926144) (H := 4135003358) (e := 31)
    (cost := (fun f => if f=9343 then (55/8419164099:ℚ) else if f=1048573 then (9/9663648746:ℚ) else if f=6697087 then (42/4500442421:ℚ) else (1/2067501665:ℚ))) (rate := (1/2067501665:ℚ))
    (children := {s80}) (ds := [3,5,7,11,13,17,31,43,61,83,233,397,1171,1483,3659,5821]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n80

abbrev s82 : State := (63926143,0,5316911983139663491615228241121378304,{47,9343,16381,274423,1048573,6697087,63926143})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n82 : Good 26 s82 := by
  refine Good.node (z := 63926144) (H := 2698268589) (e := 31)
    (cost := (fun f => if f=47 then (57/6059888584:ℚ) else if f=9343 then (23/3520741351:ℚ) else if f=1048573 then (7/7516171224:ℚ) else if f=6697087 then (87/9322345012:ℚ) else (1/1349134285:ℚ))) (rate := (1/1349134285:ℚ))
    (children := ∅) (ds := [3,5,7,11,13,233,1381,7247]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s83 : State := (6697087,0,41538374868278621028243970633760768,{47,9343,16381,274423,499423,1048573,6697087})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n83 : Good 27 s83 := by
  refine Good.node (z := 63926144) (H := 1950011128) (e := 31)
    (cost := (fun f => if f=47 then (21/2302203850:ℚ) else if f=9343 then (47/7194558405:ℚ) else if f=6697087 then (63/6750663632:ℚ) else (3/2925016672:ℚ))) (rate := (3/2925016672:ℚ))
    (children := {s81,s82}) (ds := [3,5,7,11,13,17,19,31,37,43,47,233,1381,2111,3659,5821]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n81
    · exact n82

abbrev s84 : State := (26788351,0,166153499473114484112975882535043072,{47,9343,16381,274423,499423,1048573,26788351})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n84 : Good 27 s84 := by
  refine Good.node (z := 26788352) (H := 653210902) (e := 31)
    (cost := (fun f => if f=9343 then (37/5663801283:ℚ) else if f=16381 then (481/8068362781:ℚ) else if f=499423 then (274/8757881451:ℚ) else (10/3266054483:ℚ))) (rate := (10/3266054483:ℚ))
    (children := ∅) (ds := [3,5,7,11,13,31,83,233,2111,3389,3659,5821]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s85 : State := (1048573,0,324518553658426726783156020576256,{47,9343,16381,52321,274423,499423,1048573})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n85 : Good 28 s85 := by
  refine Good.node (z := 26788352) (H := 534685134) (e := 31)
    (cost := (fun f => if f=9343 then (39/5969952715:ℚ) else if f=16381 then (596/9997389227:ℚ) else if f=499423 then (125/3995383872:ℚ) else (34/9089647203:ℚ))) (rate := (34/9089647203:ℚ))
    (children := {s73,s74,s75,s76,s83,s84}) (ds := [3,5,7,11,13,17,19,31,41,43,47,83,233,331,409,1303,2111,3659,5821]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n73
    · exact n74
    · exact n75
    · exact n76
    · exact n83
    · exact n84

abbrev s86 : State := (1756483,0,20769187434139310514121985316880384,{16381,274423,499423,524287,1674271,1756483})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n86 : Good 27 s86 := by
  exact Good.full (by decide +kernel)

abbrev s87 : State := (3079627,0,166153499473114484112975882535043072,{9343,499423,524287,1674271,2195383,3079627})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n87 : Good 26 s87 := by
  exact Good.full (by decide +kernel)

abbrev s88 : State := (306151423,0,11417981541647679048466287755595961091061972992,{47,1674271,2195383,16777183,33548287,63926143,306151423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n88 : Good 23 s88 := by
  exact Good.full (by decide +kernel)

abbrev s89 : State := (2147483647,0,748288838313422294120286634350736906063837462003712,{47,9343,1674271,2195383,16777183,33548287,63926143,2147483647})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n89 : Good 23 s89 := by
  refine Good.node (z := 2147483648) (H := 108309679296) (e := 61)
    (cost := (fun f => if f=47 then (313513914470788193828008299138754189025723874402973567824329164953465243679305535/509258994647846988352325517943524473926295706145658674103166964763580611779447396925177856:ℚ) else if f=63926143 then (82982969856523257926266332840370305253018639435532464912779913130028109369989505/339505996431897992234883678629016315950863804097105782735444643175720407852964931283451904:ℚ) else (37615031504363276942070763023283127585503531747306039970526959613068606613831241/2037035978591387953409302071774097895705182824582634696412667859054322447117789587700711424:ℚ))) (rate := (37615031504363276942070763023283127585503531747306039970526959613068606613831241/2037035978591387953409302071774097895705182824582634696412667859054322447117789587700711424:ℚ))
    (children := ∅) (ds := [3,5,7,13,17,23,29,31,41,59,127,223,359,431,1129,2351,6361,9241,13367,33773,179951]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s90 : State := (63926143,0,348449143727040986586495598010130648530944,{47,9343,1674271,2195383,16777183,33548287,63926143})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n90 : Good 24 s90 := by
  refine Good.node (z := 2147483648) (H := 69903605823) (e := 61)
    (cost := (fun f => if f=47 then (95723616374205520449055787067215518039050598782258819175082531897859189/158094799420792978096602790395551876326285153824552398435770087694511979607621632:ℚ) else if f=63926143 then (231851739525053613026201649343480695875371589863517249780861560854796099/948568796524757868579616742373311257957710922947314390614620526167071877645729792:ℚ) else (9046446095444364724832379287702614593575953664803380261850606434287315/316189598841585956193205580791103752652570307649104796871540175389023959215243264:ℚ))) (rate := (9046446095444364724832379287702614593575953664803380261850606434287315/316189598841585956193205580791103752652570307649104796871540175389023959215243264:ℚ))
    (children := {s88,s89}) (ds := [3,5,7,11,17,19,23,29,31,59,127,149,223,233,359,397,431,1051,1129,1171,1483,2351,6361,13367,33773,179951]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n88
    · exact n89

abbrev s91 : State := (33548287,0,2722258935367507707706996859454145691648,{47,9343,499423,1674271,2195383,16777183,33548287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n91 : Good 25 s91 := by
  refine Good.node (z := 63926144) (H := 6389164882) (e := 31)
    (cost := (fun f => if f=47 then (3/9343953004:ℚ) else if f=9343 then (22/3367665641:ℚ) else (3/9583747258:ℚ))) (rate := (3/9583747258:ℚ))
    (children := {s90}) (ds := [3,5,7,11,13,17,19,29,31,43,59,71,149,233,359,397,1051,1171,1483,3659]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n90

abbrev s92 : State := (63926143,0,170141183460469231731687303715884105728,{47,9343,16381,1674271,2195383,16777183,63926143})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n92 : Good 25 s92 := by
  refine Good.node (z := 63926144) (H := 3505263780) (e := 31)
    (cost := (fun f => if f=47 then (83/8666815044:ℚ) else if f=9343 then (58/8878391229:ℚ) else (1/1752631878:ℚ))) (rate := (1/1752631878:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,233,359,1051,1381,7247]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s93 : State := (16777183,0,1329227995784915872903807060280344576,{47,9343,16381,499423,1674271,2195383,16777183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n93 : Good 26 s93 := by
  refine Good.node (z := 63926144) (H := 2339209770) (e := 31)
    (cost := (fun f => if f=47 then (31/3336081119:ℚ) else if f=9343 then (28/4286119905:ℚ) else (8/9356839015:ℚ))) (rate := (8/9356839015:ℚ))
    (children := {s91,s92}) (ds := [3,5,7,11,13,17,19,31,37,71,233,1051,1381,2111,3659,7247]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n91
    · exact n92

abbrev s94 : State := (33548287,0,85070591730234615865843651857942052864,{47,9343,499423,524287,1674271,2195383,33548287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n94 : Good 26 s94 := by
  refine Good.node (z := 33548288) (H := 1431892583) (e := 31)
    (cost := (fun f => if f=9343 then (47/7194558412:ℚ) else if f=499423 then (291/9301253656:ℚ) else (7/5011624005:ℚ))) (rate := (7/5011624005:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,31,37,71,149,233,397,1051,1171,1483,3659]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s95 : State := (2195383,0,41538374868278621028243970633760768,{47,9343,16381,499423,524287,1674271,2195383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n95 : Good 27 s95 := by
  refine Good.node (z := 33548288) (H := 1031612518) (e := 31)
    (cost := (fun f => if f=47 then (41/4994751149:ℚ) else if f=9343 then (27/4133044196:ℚ) else if f=499423 then (45/1438338194:ℚ) else (14/7221287575:ℚ))) (rate := (14/7221287575:ℚ))
    (children := {s87,s93,s94}) (ds := [3,5,7,11,17,19,31,37,41,43,47,71,233,1051,1381,2111,3659]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n87
    · exact n93
    · exact n94

abbrev s96 : State := (3079627,0,20769187434139310514121985316880384,{9343,274423,499423,524287,1674271,3079627})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n96 : Good 27 s96 := by
  refine Good.node (z := 3079628) (H := 421201876) (e := 31)
    (cost := (fun f => if f=9343 then (50/7653785493:ℚ) else if f=499423 then (279/8917696808:ℚ) else if f=524287 then (499/4185906908:ℚ) else (35/7371032727:ℚ))) (rate := (35/7371032727:ℚ))
    (children := ∅) (ds := [3,5,7,13,17,19,31,41,47,71,127,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s97 : State := (1674271,0,5192296858534827628530496329220096,{47,9343,16381,274423,499423,524287,1674271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n97 : Good 28 s97 := by
  refine Good.node (z := 3079628) (H := 195684164) (e := 31)
    (cost := (fun f => if f=16381 then (177/2969023310:ℚ) else if f=499423 then (269/8598066076:ℚ) else if f=524287 then (181/1518334970:ℚ) else (80/7827366477:ℚ))) (rate := (80/7827366477:ℚ))
    (children := {s86,s95,s96}) (ds := [3,5,7,13,17,19,31,41,43,47,71,233,2111,3659,5821]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n86
    · exact n95
    · exact n96

abbrev s98 : State := (6697087,0,664613997892457936451903530140172288,{16381,499423,524287,1756483,2195383,6697087})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n98 : Good 26 s98 := by
  exact Good.full (by decide +kernel)

abbrev s99 : State := (63926143,0,22300745198530623141535718272648361505980416,{1756483,2195383,16777183,26788351,33548287,63926143})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n99 : Good 23 s99 := by
  exact Good.full (by decide +kernel)

abbrev s100 : State := (33548287,0,174224571863520493293247799005065324265472,{499423,1756483,2195383,16777183,26788351,33548287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n100 : Good 24 s100 := by
  refine Good.node (z := 63926144) (H := 12751263151) (e := 31)
    (cost := (fun f => if f=26788351 then (5/8572272291:ℚ) else (1/6375631569:ℚ))) (rate := (1/6375631569:ℚ))
    (children := {s99}) (ds := [3,5,7,11,13,17,19,31,59,67,233,397,467,1051,1483,3389]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n99

abbrev s101 : State := (63926143,0,10889035741470030830827987437816582766592,{16381,1756483,2195383,16777183,26788351,63926143})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n101 : Good 24 s101 := by
  refine Good.node (z := 63926144) (H := 4543990412) (e := 31)
    (cost := (fun f => if f=26788351 then (1/1714454460:ℚ) else (3/6815985611:ℚ))) (rate := (3/6815985611:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,59,67,233,467,1051,1381,7247]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s102 : State := (26788351,0,85070591730234615865843651857942052864,{16381,499423,1756483,2195383,16777183,26788351})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n102 : Good 25 s102 := by
  refine Good.node (z := 63926144) (H := 2656032591) (e := 31)
    (cost := (fun _ => (5/6640081469:ℚ))) (rate := (5/6640081469:ℚ))
    (children := {s100,s101}) (ds := [3,5,7,11,13,17,19,31,67,233,1051,1381,3389,7247]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n100
    · exact n101

abbrev s103 : State := (33548287,0,340282366920938463463374607431768211456,{52321,499423,1756483,2195383,16777183,33548287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n103 : Good 25 s103 := by
  refine Good.node (z := 33548288) (H := 2213759888) (e := 31)
    (cost := (fun f => if f=499423 then (131/4187162300:ℚ) else (8/8855039543:ℚ))) (rate := (8/8855039543:ℚ))
    (children := ∅) (ds := [3,5,7,17,19,31,41,67,233,397,827,1051,1483]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s104 : State := (16777183,0,166153499473114484112975882535043072,{16381,52321,499423,1756483,2195383,16777183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n104 : Good 26 s104 := by
  refine Good.node (z := 33548288) (H := 1333692607) (e := 31)
    (cost := (fun f => if f=499423 then (305/9748736652:ℚ) else (5/3334231513:ℚ))) (rate := (5/3334231513:ℚ))
    (children := {s102,s103}) (ds := [3,5,7,19,31,41,67,233,1051,1381]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n102
    · exact n103

abbrev s105 : State := (33548287,0,5444517870735015415413993718908291383296,{499423,524287,1756483,2195383,26788351,33548287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n105 : Good 25 s105 := by
  refine Good.node (z := 33548288) (H := 1482643033) (e := 31)
    (cost := (fun f => if f=499423 then (1/31963071:ℚ) else (13/9637179701:ℚ))) (rate := (13/9637179701:ℚ))
    (children := ∅) (ds := [3,5,7,11,31,67,233,397,1051,1483,3389]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s106 : State := (26788351,0,2658455991569831745807614120560689152,{16381,499423,524287,1756483,2195383,26788351})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n106 : Good 26 s106 := by
  refine Good.node (z := 33548288) (H := 1028225863) (e := 31)
    (cost := (fun f => if f=499423 then (101/3228270170:ℚ) else (6/3084677585:ℚ))) (rate := (6/3084677585:ℚ))
    (children := {s105}) (ds := [3,5,7,11,31,67,233,1051,1381,3389]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n105

abbrev s107 : State := (2195383,0,5192296858534827628530496329220096,{16381,52321,499423,524287,1756483,2195383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n107 : Good 27 s107 := by
  refine Good.node (z := 26788352) (H := 743027337) (e := 31)
    (cost := (fun f => if f=16381 then (201/3371602742:ℚ) else if f=499423 then (301/9620884365:ℚ) else (25/9287841593:ℚ))) (rate := (25/9287841593:ℚ))
    (children := {s98,s104,s106}) (ds := [3,5,7,19,31,41,47,67,233,1051]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n98
    · exact n104
    · exact n106

abbrev s108 : State := (6697087,0,83076749736557242056487941267521536,{16381,274423,499423,524287,1756483,6697087})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n108 : Good 27 s108 := by
  refine Good.node (z := 6697088) (H := 226877186) (e := 31)
    (cost := (fun f => if f=16381 then (1/16774143:ℚ) else if f=499423 then (268/8566103021:ℚ) else if f=524287 then (800/6710872797:ℚ) else if f=6697087 then (93/9965265344:ℚ) else (68/7713824201:ℚ))) (rate := (68/7713824201:ℚ))
    (children := ∅) (ds := [3,5,7,13,31,47,67,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s109 : State := (1756483,0,649037107316853453566312041152512,{16381,52321,274423,499423,524287,1756483})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n109 : Good 28 s109 := by
  refine Good.node (z := 6697088) (H := 169466919) (e := 31)
    (cost := (fun f => if f=16381 then (584/9796099497:ℚ) else if f=52321 then (457/6121137965:ℚ) else if f=499423 then (202/6456540321:ℚ) else if f=524287 then (1/8388591:ℚ) else (19/1609935709:ℚ))) (rate := (19/1609935709:ℚ))
    (children := {s107,s108}) (ds := [3,5,7,13,31,47,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n107
    · exact n108

abbrev s110 : State := (6697087,0,664613997892457936451903530140172288,{9343,499423,524287,2195383,3079627,6697087})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n110 : Good 26 s110 := by
  refine Good.node (z := 6697088) (H := 435027319) (e := 31)
    (cost := (fun f => if f=9343 then (25/3826892746:ℚ) else if f=499423 then (113/3611827019:ℚ) else if f=524287 then (806/6761204343:ℚ) else if f=6697087 then (52/5571976303:ℚ) else (45/9788114554:ℚ))) (rate := (45/9788114554:ℚ))
    (children := ∅) (ds := [3,5,7,13,19,31,47,127,233,1051]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s111 : State := (3079627,0,5192296858534827628530496329220096,{9343,52321,499423,524287,2195383,3079627})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n111 : Good 27 s111 := by
  refine Good.node (z := 6697088) (H := 263720581) (e := 31)
    (cost := (fun f => if f=52321 then (676/9054462297:ℚ) else if f=499423 then (254/8118620021:ℚ) else if f=524287 then (257/2155867886:ℚ) else (12/1582323479:ℚ))) (rate := (12/1582323479:ℚ))
    (children := {s110}) (ds := [3,5,7,17,19,31,47,127,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n110

abbrev s112 : State := (2195383,0,1298074214633706907132624082305024,{47,9343,16381,52321,499423,524287,2195383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n112 : Good 28 s112 := by
  refine Good.node (z := 3079628) (H := 156271391) (e := 31)
    (cost := (fun f => if f=16381 then (198/3321280313:ℚ) else if f=52321 then (2080/6964969437:ℚ) else if f=499423 then (209/6680281813:ℚ) else if f=524287 then (1141/9571382321:ℚ) else (17/1328306810:ℚ))) (rate := (17/1328306810:ℚ))
    (children := {s111}) (ds := [3,5,7,17,19,31,43,47,233,2111,3659]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n111

abbrev s113 : State := (3079627,0,649037107316853453566312041152512,{9343,52321,274423,499423,524287,3079627})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n113 : Good 28 s113 := by
  refine Good.node (z := 3079628) (H := 119804926) (e := 31)
    (cost := (fun f => if f=52321 then (1983/6640160768:ℚ) else if f=499423 then (163/5209980548:ℚ) else if f=524287 then (636/5335143871:ℚ) else (125/7487807759:ℚ))) (rate := (125/7487807759:ℚ))
    (children := ∅) (ds := [3,5,7,13,17,19,31,47,127,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s114 : State := (524287,0,162259276829213363391578010288128,{47,9343,16381,52321,274423,499423,524287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n114 : Good 29 s114 := by
  refine Good.node (z := 3079628) (H := 94876293) (e := 31)
    (cost := (fun f => if f=16381 then (463/7766428206:ℚ) else if f=52321 then (1953/6539704475:ℚ) else if f=499423 then (108/3452011655:ℚ) else if f=524287 then (934/7834943979:ℚ) else (190/9013247731:ℚ))) (rate := (190/9013247731:ℚ))
    (children := {s72,s85,s97,s109,s112,s113}) (ds := [3,5,7,13,17,19,31,43,47,233,331,2111,3659]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n72
    · exact n85
    · exact n97
    · exact n109
    · exact n112
    · exact n113

abbrev s115 : State := (2195383,0,1298074214633706907132624082305024,{9343,16381,499423,770047,1674271,2195383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n115 : Good 27 s115 := by
  refine Good.node (z := 2195384) (H := 139790109) (e := 31)
    (cost := (fun f => if f=16381 then (529/8873521633:ℚ) else if f=499423 then (120/3835568501:ℚ) else (80/5591604281:ℚ))) (rate := (80/5591604281:ℚ))
    (children := ∅) (ds := [3,5,7,19,29,31,41,47,71,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s116 : State := (1674271,0,162259276829213363391578010288128,{9343,16381,274423,499423,770047,1674271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n116 : Good 28 s116 := by
  refine Good.node (z := 2195384) (H := 85407377) (e := 31)
    (cost := (fun f => if f=16381 then (425/7129010768:ℚ) else if f=499423 then (295/9429105888:ℚ) else (162/6917997437:ℚ))) (rate := (162/6917997437:ℚ))
    (children := {s115}) (ds := [3,5,7,13,19,29,31,41,47,71,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n115

abbrev s117 : State := (770047,0,5070602400912917605986812821504,{9343,16381,52321,274423,499423,770047})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n117 : Good 29 s117 := by
  refine Good.node (z := 1674272) (H := 56556836) (e := 31)
    (cost := (fun f => if f=16381 then (545/9141907927:ℚ) else if f=52321 then (1108/3710185641:ℚ) else if f=274423 then (7543/8279883211:ℚ) else (49/1385642457:ℚ))) (rate := (49/1385642457:ℚ))
    (children := {s116}) (ds := [3,5,7,19,29,31,47,233,271,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n116

abbrev s118 : State := (1674271,0,9903520314283042199192993792,{47,9343,16381,274423,499423,1674271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n118 : Good 29 s118 := by
  refine Good.node (z := 1674272) (H := 40494390) (e := 31)
    (cost := (fun f => if f=47 then (9461/8685792472:ℚ) else if f=16381 then (265/4445147881:ℚ) else if f=274423 then (8695/9544423241:ℚ) else (386/7815417071:ℚ))) (rate := (386/7815417071:ℚ))
    (children := ∅) (ds := [3,5,7,19,31,41,47,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s119 : State := (499423,0,309485009821345068724781056,{47,9343,16381,52321,274423,499423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n119 : Good 30 s119 := by
  refine Good.node (z := 1674272) (H := 32607800) (e := 31)
    (cost := (fun f => if f=47 then (6619/6144037618:ℚ) else if f=52321 then (425/1423130774:ℚ) else if f=274423 then (5297/5814469226:ℚ) else (465/7581313189:ℚ))) (rate := (465/7581313189:ℚ))
    (children := {s114,s117,s118}) (ds := [3,5,7,19,31,47,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n114
    · exact n117
    · exact n118

abbrev s120 : State := (2195383,0,42535295865117307932921825928971026432,{9343,15607,16381,770047,1048573,1674271,2195383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n120 : Good 26 s120 := by
  exact Good.full (by decide +kernel)

abbrev s121 : State := (1674271,0,5316911983139663491615228241121378304,{9343,15607,16381,274423,770047,1048573,1674271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n121 : Good 27 s121 := by
  refine Good.node (z := 2195384) (H := 352404498) (e := 31)
    (cost := (fun f => if f=9343 then (59/9031466901:ℚ) else if f=16381 then (311/5216758471:ℚ) else (45/7929101149:ℚ))) (rate := (45/7929101149:ℚ))
    (children := {s120}) (ds := [3,5,7,13,19,29,31,41,47,59,71,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n120

abbrev s122 : State := (6697087,0,170141183460469231731687303715884105728,{9343,15607,16381,770047,1048573,2195383,6697087})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n122 : Good 26 s122 := by
  refine Good.node (z := 6697088) (H := 361133998) (e := 31)
    (cost := (fun f => if f=9343 then (29/4439195605:ℚ) else if f=16381 then (229/3841278746:ℚ) else if f=6697087 then (85/9108038216:ℚ) else (55/9931184863:ℚ))) (rate := (55/9931184863:ℚ))
    (children := ∅) (ds := [3,5,7,13,19,29,31,47,59,233,1051]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s123 : State := (2195383,0,1329227995784915872903807060280344576,{9343,15607,16381,52321,770047,1048573,2195383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n123 : Good 27 s123 := by
  refine Good.node (z := 6697088) (H := 242336300) (e := 31)
    (cost := (fun f => if f=16381 then (497/8336749070:ℚ) else if f=52321 then (746/9992054549:ℚ) else (42/5089062259:ℚ))) (rate := (42/5089062259:ℚ))
    (children := {s122}) (ds := [3,5,7,13,19,29,31,47,59,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n122

abbrev s124 : State := (1048573,0,166153499473114484112975882535043072,{9343,15607,16381,52321,274423,770047,1048573})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n124 : Good 28 s124 := by
  refine Good.node (z := 2195384) (H := 120956795) (e := 31)
    (cost := (fun f => if f=16381 then (587/9846421936:ℚ) else if f=52321 then (664/2223432551:ℚ) else (73/4414922962:ℚ))) (rate := (73/4414922962:ℚ))
    (children := {s121,s123}) (ds := [3,5,7,13,19,29,31,47,59,233,271,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n121
    · exact n123

abbrev s125 : State := (2195383,0,21267647932558653966460912964485513216,{9343,15607,16381,524287,770047,1674271,2195383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n125 : Good 27 s125 := by
  refine Good.node (z := 2195384) (H := 135749455) (e := 31)
    (cost := (fun f => if f=16381 then (536/8990940641:ℚ) else if f=524287 then (884/7415514439:ℚ) else (83/5633602312:ℚ))) (rate := (83/5633602312:ℚ))
    (children := ∅) (ds := [3,5,7,19,29,31,41,47,59,71,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s126 : State := (1674271,0,2658455991569831745807614120560689152,{9343,15607,16381,274423,524287,770047,1674271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n126 : Good 28 s126 := by
  refine Good.node (z := 2195384) (H := 86900388) (e := 31)
    (cost := (fun f => if f=16381 then (523/8772876773:ℚ) else if f=524287 then (1156/9697211183:ℚ) else (83/3606366049:ℚ))) (rate := (83/3606366049:ℚ))
    (children := {s125}) (ds := [3,5,7,13,19,29,31,41,47,59,71,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n125

abbrev s127 : State := (770047,0,83076749736557242056487941267521536,{9343,15607,16381,52321,274423,524287,770047})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n127 : Good 29 s127 := by
  refine Good.node (z := 1674272) (H := 59041671) (e := 31)
    (cost := (fun f => if f=16381 then (508/8521264585:ℚ) else if f=52321 then (2131/7135745127:ℚ) else if f=274423 then (8625/9467584871:ℚ) else if f=524287 then (351/2944395439:ℚ) else (238/7025958699:ℚ))) (rate := (238/7025958699:ℚ))
    (children := {s124,s126}) (ds := [3,5,7,19,29,31,47,59,233,271,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n124
    · exact n126

abbrev s128 : State := (2195383,0,10384593717069655257060992658440192,{15607,16381,1048573,1674271,1756483,2195383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n128 : Good 26 s128 := by
  refine Good.node (z := 2195384) (H := 170665425) (e := 31)
    (cost := (fun f => if f=16381 then (567/9510939064:ℚ) else (115/9813261794:ℚ))) (rate := (115/9813261794:ℚ))
    (children := ∅) (ds := [3,5,7,13,31,41,47,59,71,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s129 : State := (1756483,0,1298074214633706907132624082305024,{15607,16381,274423,1048573,1674271,1756483})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n129 : Good 27 s129 := by
  refine Good.node (z := 2195384) (H := 96020648) (e := 31)
    (cost := (fun f => if f=16381 then (284/4763856611:ℚ) else (69/3312712294:ℚ))) (rate := (69/3312712294:ℚ))
    (children := {s128}) (ds := [3,5,7,13,31,41,47,59,71,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n128

abbrev s130 : State := (2195383,0,2596148429267413814265248164610048,{47,9343,15607,16381,1048573,1674271,2195383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n130 : Good 27 s130 := by
  refine Good.node (z := 2195384) (H := 95216613) (e := 31)
    (cost := (fun f => if f=47 then (1759/2982296394:ℚ) else if f=16381 then (112/1878704015:ℚ) else (23/1094991034:ℚ))) (rate := (23/1094991034:ℚ))
    (children := ∅) (ds := [3,5,7,19,31,41,47,59,71,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s131 : State := (1674271,0,324518553658426726783156020576256,{47,9343,15607,16381,274423,1048573,1674271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n131 : Good 28 s131 := by
  refine Good.node (z := 2195384) (H := 68290692) (e := 31)
    (cost := (fun f => if f=47 then (5723/9703059844:ℚ) else if f=16381 then (463/7766428199:ℚ) else (214/7307103893:ℚ))) (rate := (214/7307103893:ℚ))
    (children := {s129,s130}) (ds := [3,5,7,13,19,31,41,47,59,71,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n129
    · exact n130

abbrev s132 : State := (1756483,0,40564819207303340847894502572032,{15607,16381,52321,274423,1048573,1756483})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n132 : Good 28 s132 := by
  refine Good.node (z := 1756484) (H := 61023366) (e := 31)
    (cost := (fun f => if f=16381 then (451/7565138470:ℚ) else if f=52321 then (2986/9998749397:ℚ) else if f=274423 then (8314/9126202973:ℚ) else (325/9916296743:ℚ))) (rate := (325/9916296743:ℚ))
    (children := ∅) (ds := [3,5,7,31,47,59,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s133 : State := (1048573,0,10141204801825835211973625643008,{47,9343,15607,16381,52321,274423,1048573})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n133 : Good 29 s133 := by
  refine Good.node (z := 1756484) (H := 49818056) (e := 31)
    (cost := (fun f => if f=47 then (5742/9735273391:ℚ) else if f=16381 then (566/9494164915:ℚ) else if f=52321 then (2949/9874853296:ℚ) else if f=274423 then (3442/3778252421:ℚ) else (188/4682897115:ℚ))) (rate := (188/4682897115:ℚ))
    (children := {s131,s132}) (ds := [3,5,7,19,31,47,59,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n131
    · exact n132

abbrev s134 : State := (1674271,0,162259276829213363391578010288128,{47,9343,15607,16381,274423,524287,1674271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n134 : Good 29 s134 := by
  refine Good.node (z := 1674272) (H := 42894425) (e := 31)
    (cost := (fun f => if f=47 then (5303/4856167005:ℚ) else if f=16381 then (497/8336749046:ℚ) else if f=274423 then (6129/6727748137:ℚ) else if f=524287 then (851/7138690929:ℚ) else (345/7399288099:ℚ))) (rate := (345/7399288099:ℚ))
    (children := ∅) (ds := [3,5,7,19,31,41,47,59,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s135 : State := (524287,0,5070602400912917605986812821504,{47,9343,15607,16381,52321,274423,524287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n135 : Good 30 s135 := by
  refine Good.node (z := 1674272) (H := 34791313) (e := 31)
    (cost := (fun f => if f=47 then (8984/8309639469:ℚ) else if f=16381 then (421/7061914129:ℚ) else if f=52321 then (1921/6432551093:ℚ) else if f=274423 then (1/1097691:ℚ) else if f=524287 then (724/6073339873:ℚ) else (487/8471684432:ℚ))) (rate := (487/8471684432:ℚ))
    (children := {s127,s133,s134}) (ds := [3,5,7,19,31,47,59,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n127
    · exact n133
    · exact n134

abbrev s136 : State := (770047,0,158456325028528675187087900672,{9343,15607,16381,52321,274423,770047})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n136 : Good 30 s136 := by
  refine Good.node (z := 770048) (H := 26522132) (e := 31)
    (cost := (fun f => if f=52321 then (10181/8522871429:ℚ) else if f=274423 then (5701/6257936386:ℚ) else (628/8327949079:ℚ))) (rate := (628/8327949079:ℚ))
    (children := ∅) (ds := [3,5,7,19,29,31,47,59,233,271,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s137 : State := (274423,0,9671406556917033397649408,{47,9343,15607,16381,52321,274423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n137 : Good 31 s137 := by
  refine Good.node (z := 770048) (H := 19727557) (e := 31)
    (cost := (fun f => if f=47 then (9598/9253237429:ℚ) else if f=52321 then (11238/9407723123:ℚ) else if f=274423 then (8639/9482952539:ℚ) else (928/9153585915:ℚ))) (rate := (928/9153585915:ℚ))
    (children := {s119,s135,s136}) (ds := [3,5,7,19,31,47,59,89,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n119
    · exact n135
    · exact n136

abbrev s138 : State := (1048573,0,664613997892457936451903530140172288,{9343,16381,34303,52321,499423,770047,1048573})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n138 : Good 28 s138 := by
  refine Good.node (z := 1048574) (H := 43118538) (e := 31)
    (cost := (fun f => if f=16381 then (317/5317403302:ℚ) else if f=52321 then (1/837135:ℚ) else (278/5993476617:ℚ))) (rate := (278/5993476617:ℚ))
    (children := ∅) (ds := [3,5,7,19,29,31,47,83,233,271,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s139 : State := (770047,0,332306998946228968225951765070086144,{9343,16381,34303,52321,499423,524287,770047})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n139 : Good 29 s139 := by
  refine Good.node (z := 1048574) (H := 31385702) (e := 31)
    (cost := (fun f => if f=52321 then (9112/7627974117:ℚ) else if f=524287 then (553/4638890797:ℚ) else (548/8599682043:ℚ))) (rate := (548/8599682043:ℚ))
    (children := {s138}) (ds := [3,5,7,19,29,31,47,83,233,271,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n138

abbrev s140 : State := (524287,0,20282409603651670423947251286016,{47,9343,16381,34303,52321,499423,524287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n140 : Good 30 s140 := by
  refine Good.node (z := 770048) (H := 22900463) (e := 31)
    (cost := (fun f => if f=47 then (5042/4795943455:ℚ) else if f=52321 then (11153/9336566649:ℚ) else if f=524287 then (19073/9999706877:ℚ) else (748/8564772727:ℚ))) (rate := (748/8564772727:ℚ))
    (children := {s139}) (ds := [3,5,7,19,31,47,83,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n139

abbrev s141 : State := (499423,0,38685626227668133590597632,{47,9343,16381,34303,52321,499423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n141 : Good 31 s141 := by
  refine Good.node (z := 524288) (H := 14901496) (e := 31)
    (cost := (fun f => if f=47 then (10969/4223317285:ℚ) else if f=52321 then (2519/2108743063:ℚ) else (767/5714723279:ℚ))) (rate := (767/5714723279:ℚ))
    (children := {s140}) (ds := [3,5,7,19,31,47,83,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n140

abbrev s142 : State := (524287,0,633825300114114700748351602688,{47,9343,15607,16381,34303,52321,524287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n142 : Good 31 s142 := by
  refine Good.node (z := 524288) (H := 16162938) (e := 31)
    (cost := (fun f => if f=47 then (23145/8911357331:ℚ) else if f=52321 then (4927/4124564141:ℚ) else if f=524287 then (3953/2072502557:ℚ) else (1039/8396645693:ℚ))) (rate := (1039/8396645693:ℚ))
    (children := ∅) (ds := [3,5,7,31,47,59,83,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s143 : State := (52321,0,1208925819614629174706176,{47,9343,15607,16381,34303,52321})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n143 : Good 32 s143 := by
  refine Good.node (z := 524288) (H := 11477065) (e := 31)
    (cost := (fun f => if f=47 then (18734/7213020881:ℚ) else if f=52321 then (5954/4984301783:ℚ) else (1577/9049664873:ℚ))) (rate := (1577/9049664873:ℚ))
    (children := {s71,s137,s141,s142}) (ds := [3,5,7,11,19,31,41,47,59,83,89,233,269,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact n71
    · exact n137
    · exact n141
    · exact n142

abbrev s144 : State := (274423,0,633825300114114700748351602688,{47,9343,15607,16381,26161,131071,274423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n144 : Good 31 s144 := by
  refine Good.node (z := 274424) (H := 6645681) (e := 19)
    (cost := (fun f => if f=47 then (20240/7792865513:ℚ) else if f=15607 then (20294/5067635033:ℚ) else if f=131071 then (2326/4877935975:ℚ) else if f=274423 then (6109/6705794298:ℚ) else (2490/8273871571:ℚ))) (rate := (2490/8273871571:ℚ))
    (children := ∅) (ds := [3,5,7,13,19,233,331,709]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s145 : State := (131071,0,79228162514264337593543950336,{47,9343,15607,16381,26161,34303,131071})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n145 : Good 32 s145 := by
  refine Good.node (z := 274424) (H := 5446612) (e := 19)
    (cost := (fun f => if f=47 then (18294/7043610757:ℚ) else if f=15607 then (11558/2886159737:ℚ) else if f=131071 then (3493/7325292502:ℚ) else (2220/6045738197:ℚ))) (rate := (2220/6045738197:ℚ))
    (children := {s144}) (ds := [3,5,7,11,13,19,83,233,331,709]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n144

abbrev s146 : State := (34303,0,604462909807314587353088,{47,9343,15607,16381,26161,34303})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n146 : Good 33 s146 := by
  refine Good.node (z := 131072) (H := 3593854) (e := 19)
    (cost := (fun f => if f=47 then (23686/9119654759:ℚ) else if f=15607 then (13796/3445012951:ℚ) else if f=34303 then (55523/7618366350:ℚ) else (5217/9374565491:ℚ))) (rate := (5217/9374565491:ℚ))
    (children := {s143,s145}) (ds := [3,5,7,11,13,17,19,41,233,331,709]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n143
    · exact n145

abbrev s147 : State := (1048573,0,1329227995784915872903807060280344576,{9343,16381,52321,131071,403063,499423,1048573})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n147 : Good 27 s147 := by
  refine Good.node (z := 1048574) (H := 36147574) (e := 31)
    (cost := (fun f => if f=16381 then (513/8605135300:ℚ) else if f=52321 then (7954/6658571787:ℚ) else if f=131071 then (2622/5498687969:ℚ) else (464/8386236863:ℚ))) (rate := (464/8386236863:ℚ))
    (children := ∅) (ds := [3,5,7,19,31,47,233,269,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s148 : State := (524287,0,664613997892457936451903530140172288,{9343,16381,52321,131071,403063,499423,524287})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n148 : Good 28 s148 := by
  refine Good.node (z := 1048574) (H := 27522332) (e := 31)
    (cost := (fun f => if f=52321 then (5881/4923190934:ℚ) else if f=131071 then (2393/5018444048:ℚ) else if f=524287 then (239/2004873237:ℚ) else (576/7926431317:ℚ))) (rate := (576/7926431317:ℚ))
    (children := {s147}) (ds := [3,5,7,13,19,31,47,233,269,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n147

abbrev s149 : State := (499423,0,1267650600228229401496703205376,{9343,16381,52321,131071,403063,499423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n149 : Good 29 s149 := by
  refine Good.node (z := 524288) (H := 16937396) (e := 31)
    (cost := (fun f => if f=52321 then (3406/2851281809:ℚ) else if f=131071 then (4282/8979932047:ℚ) else (977/8273917437:ℚ))) (rate := (977/8273917437:ℚ))
    (children := {s148}) (ds := [3,5,7,13,19,31,47,233,269,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n148

abbrev s150 : State := (403063,0,39614081257132168796771975168,{9343,15607,16381,52321,131071,403063})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n150 : Good 30 s150 := by
  refine Good.node (z := 499424) (H := 12647998) (e := 19)
    (cost := (fun f => if f=52321 then (4633/3878446450:ℚ) else if f=131071 then (2893/6067011536:ℚ) else (1555/9833817576:ℚ))) (rate := (1555/9833817576:ℚ))
    (children := {s149}) (ds := [3,5,7,13,19,59,89,233,269,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n149

abbrev s151 : State := (499423,0,158456325028528675187087900672,{9343,16381,50383,52321,131071,499423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n151 : Good 30 s151 := by
  refine Good.node (z := 499424) (H := 11925950) (e := 19)
    (cost := (fun f => if f=52321 then (8051/6739773874:ℚ) else if f=131071 then (3567/7480480519:ℚ) else (1467/8747683541:ℚ))) (rate := (1467/8747683541:ℚ))
    (children := ∅) (ds := [3,5,7,13,19,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s152 : State := (131071,0,4951760157141521099596496896,{9343,15607,16381,50383,52321,131071})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n152 : Good 31 s152 := by
  refine Good.node (z := 499424) (H := 9627080) (e := 19)
    (cost := (fun f => if f=52321 then (2260/1891925099:ℚ) else if f=131071 then (3039/6373193252:ℚ) else (1337/6435702271:ℚ))) (rate := (1337/6435702271:ℚ))
    (children := {s150,s151}) (ds := [3,5,7,11,13,19,59,89,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n150
    · exact n151

abbrev s153 : State := (52321,0,37778931862957161709568,{9343,15607,16381,50383,52321})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n153 : Good 32 s153 := by
  refine Good.node (z := 131072) (H := 4995371) (e := 19)
    (cost := (fun f => if f=15607 then (5790/1445826689:ℚ) else if f=50383 then (10486/2113254065:ℚ) else if f=52321 then (11434/9571801569:ℚ) else (3824/9551147367:ℚ))) (rate := (3824/9551147367:ℚ))
    (children := {s152}) (ds := [3,5,7,19,41,89,233,269,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n152

abbrev s154 : State := (50383,0,18889465931478580854784,{9343,15607,16381,26161,50383})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n154 : Good 33 s154 := by
  refine Good.node (z := 52322) (H := 2423998) (e := 17)
    (cost := (fun f => if f=15607 then (38649/9651080437:ℚ) else if f=50383 then (38494/7757734303:ℚ) else (7730/9368748309:ℚ))) (rate := (7730/9368748309:ℚ))
    (children := {s153}) (ds := [3,5,7,13,19,41,233,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n153

abbrev s155 : State := (52321,0,2361183241434822606848,{47,67,9343,15607,16381,52321})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n155 : Good 33 s155 := by
  refine Good.node (z := 52322) (H := 2641039) (e := 17)
    (cost := (fun f => if f=47 then (16618/6398312197:ℚ) else if f=67 then (1535/1826908754:ℚ) else if f=15607 then (28692/7164708001:ℚ) else if f=52321 then (8947/7489846833:ℚ) else (1281/1691584828:ℚ))) (rate := (1281/1691584828:ℚ))
    (children := ∅) (ds := [3,5,7,11,19,41,89,233,269,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s156 : State := (26161,0,1180591620717411303424,{47,67,9343,15607,16381,26161})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n156 : Good 34 s156 := by
  refine Good.node (z := 52322) (H := 1755138) (e := 17)
    (cost := (fun f => if f=47 then (7971/3069018320:ℚ) else if f=15607 then (24731/6175602736:ℚ) else (11285/9903360509:ℚ))) (rate := (11285/9903360509:ℚ))
    (children := {s146,s154,s155}) (ds := [3,5,7,11,13,17,19,41,181,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n146
    · exact n154
    · exact n155

abbrev s157 : State := (34303,0,302231454903657293676544,{47,103,127,9343,15607,16381,34303})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n157 : Good 34 s157 := by
  refine Good.node (z := 34304) (H := 1665466) (e := 17)
    (cost := (fun f => if f=47 then (23816/9169707753:ℚ) else if f=103 then (49913/5264374015:ℚ) else if f=15607 then (9711/2424943516:ℚ) else if f=34303 then (42932/5890742649:ℚ) else (5133/4274415902:ℚ))) (rate := (5133/4274415902:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,41,43,227,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s158 : State := (16381,0,590295810358705651712,{47,67,103,127,9343,15607,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n158 : Good 35 s158 := by
  refine Good.node (z := 34304) (H := 1155502) (e := 17)
    (cost := (fun f => if f=47 then (25671/9883925350:ℚ) else if f=67 then (363346/9793832733:ℚ) else if f=103 then (84319/8893209235:ℚ) else if f=15607 then (17137/4279297396:ℚ) else (14471/8360627444:ℚ))) (rate := (14471/8360627444:ℚ))
    (children := {s156,s157}) (ds := [3,5,7,11,17,19,41,43,181,227]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n156
    · exact n157

abbrev s159 : State := (34303,0,302231454903657293676544,{47,8191,9343,15607,26161,34303})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n159 : Good 34 s159 := by
  refine Good.node (z := 34304) (H := 1125288) (e := 17)
    (cost := (fun f => if f=8191 then (50509/6619456985:ℚ) else if f=9343 then (3127/1759386206:ℚ) else if f=15607 then (28095/7015630522:ℚ) else if f=26161 then (296397/7753745519:ℚ) else if f=34303 then (33954/4658862281:ℚ) else (1615/621812142:ℚ))) (rate := (3127/1759386206:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,41]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s160 : State := (26161,0,590295810358705651712,{47,67,8191,9343,15607,26161})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n160 : Good 35 s160 := by
  refine Good.node (z := 34304) (H := 847352) (e := 17)
    (cost := (fun f => if f=67 then (297863/8028767067:ℚ) else if f=8191 then (57589/7547326386:ℚ) else if f=9343 then (9759/4134649186:ℚ) else if f=15607 then (5515/1377156159:ℚ) else if f=26161 then (307813/8052388076:ℚ) else (23671/9113879386:ℚ))) (rate := (9759/4134649186:ℚ))
    (children := {s159}) (ds := [3,5,7,11,17,41]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n159

abbrev s161 : State := (15607,0,295147905179352825856,{47,67,103,127,8191,9343,15607})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n161 : Good 36 s161 := by
  refine Good.node (z := 26162) (H := 704074) (e := 17)
    (cost := (fun f => if f=67 then (439451/7537024100:ℚ) else if f=103 then (55217/5823792201:ℚ) else if f=8191 then (33267/4359806678:ℚ) else if f=15607 then (36687/9161147378:ℚ) else (12340/4344130357:ℚ))) (rate := (12340/4344130357:ℚ))
    (children := {s158,s160}) (ds := [3,5,7,11,17,41,43,227]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n158
    · exact n160

abbrev s162 : State := (34303,0,75557863725914323419136,{47,1951,9343,16381,26161,34303})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n162 : Good 34 s162 := by
  refine Good.node (z := 34304) (H := 1088220) (e := 17)
    (cost := (fun f => if f=47 then (15341/5906637832:ℚ) else if f=1951 then (71363/8910598255:ℚ) else if f=26161 then (369719/9671849035:ℚ) else if f=34303 then (63776/8750768733:ℚ) else (13915/7571283678:ℚ))) (rate := (13915/7571283678:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,41,149]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s163 : State := (26161,0,147573952589676412928,{47,67,1951,9343,16381,26161})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n163 : Good 35 s163 := by
  refine Good.node (z := 34304) (H := 826162) (e := 17)
    (cost := (fun f => if f=47 then (4043/1556647988:ℚ) else if f=67 then (58054/1564820213:ℚ) else if f=1951 then (42552/5313170359:ℚ) else if f=26161 then (310447/8121293517:ℚ) else (2019/834009526:ℚ))) (rate := (2019/834009526:ℚ))
    (children := {s162}) (ds := [3,5,7,11,17,19,41,149,181]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n162

abbrev s164 : State := (16381,0,73786976294838206464,{47,67,103,127,1951,9343,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n164 : Good 36 s164 := by
  refine Good.node (z := 26162) (H := 690693) (e := 17)
    (cost := (fun f => if f=67 then (1/17151:ℚ) else if f=103 then (35489/3743060318:ℚ) else if f=1951 then (1/124863:ℚ) else (3175/1096473543:ℚ))) (rate := (3175/1096473543:ℚ))
    (children := {s163}) (ds := [3,5,7,11,17,19,41,43,149,181,227]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n163

abbrev s165 : State := (9343,0,36893488147419103232,{47,67,103,127,1951,8191,9343})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n165 : Good 37 s165 := by
  refine Good.node (z := 16382) (H := 499335) (e := 17)
    (cost := (fun f => if f=67 then (381971/6551184617:ℚ) else if f=103 then (84755/8939194598:ℚ) else if f=127 then (366921/5478778066:ℚ) else if f=1951 then (3892/485966795:ℚ) else if f=8191 then (59819/7839578995:ℚ) else (22433/5600779767:ℚ))) (rate := (22433/5600779767:ℚ))
    (children := {s55,s161,s164}) (ds := [3,5,7,11,17,37,41,53,149]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n55
    · exact n161
    · exact n164

abbrev s166 : State := (131071,0,154742504910672534362390528,{47,127,9781,13183,15607,16381,131071})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n166 : Good 33 s166 := by
  refine Good.node (z := 131072) (H := 6661888) (e := 19)
    (cost := (fun f => if f=47 then (24473/9422667866:ℚ) else if f=15607 then (30007/7493077970:ℚ) else if f=131071 then (4295/9007194783:ℚ) else (163/542943788:ℚ))) (rate := (163/542943788:ℚ))
    (children := ∅) (ds := [3,5,7,11,13,17,19,29,47,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s167 : State := (16381,0,1180591620717411303424,{47,127,9781,13183,15607,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n167 : Good 34 s167 := by
  refine Good.node (z := 131072) (H := 4142313) (e := 19)
    (cost := (fun f => if f=47 then (6689/2575418842:ℚ) else if f=15607 then (35396/8838770549:ℚ) else (2148/4448843047:ℚ))) (rate := (2148/4448843047:ℚ))
    (children := {s166}) (ds := [3,5,7,11,13,17,19,29,31,43,181,233,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n166

abbrev s168 : State := (15607,0,590295810358705651712,{47,127,8191,9781,13183,15607})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n168 : Good 35 s168 := by
  refine Good.node (z := 16382) (H := 1173954) (e := 17)
    (cost := (fun f => if f=47 then (23342/8987206851:ℚ) else if f=8191 then (60091/7875225996:ℚ) else if f=15607 then (24947/6229540287:ℚ) else (15007/8808756260:ℚ))) (rate := (15007/8808756260:ℚ))
    (children := {s167}) (ds := [3,5,7,11,13,17,31,43,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n167

abbrev s169 : State := (16381,0,147573952589676412928,{47,127,1951,9781,13183,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n169 : Good 35 s169 := by
  refine Good.node (z := 16382) (H := 1133668) (e := 17)
    (cost := (fun f => if f=47 then (3793/1460392234:ℚ) else if f=1951 then (47111/5882420792:ℚ) else (7823/4434338457:ℚ))) (rate := (7823/4434338457:ℚ))
    (children := ∅) (ds := [3,5,7,11,13,17,19,31,43,149,181,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s170 : State := (13183,0,73786976294838206464,{47,127,1951,8191,9781,13183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n170 : Good 36 s170 := by
  refine Good.node (z := 16382) (H := 670033) (e := 17)
    (cost := (fun f => if f=1951 then (76732/9580987699:ℚ) else if f=8191 then (11785/1544483172:ℚ) else (23152/7756290391:ℚ))) (rate := (23152/7756290391:ℚ))
    (children := {s168,s169}) (ds := [3,5,7,11,13,17,31,43,149,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n168
    · exact n169

abbrev s171 : State := (52321,0,36893488147419103232,{47,9781,15607,16381,52321})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n171 : Good 33 s171 := by
  refine Good.node (z := 52322) (H := 2109895) (e := 17)
    (cost := (fun f => if f=47 then (23867/9189343938:ℚ) else if f=15607 then (13864/3461993299:ℚ) else if f=52321 then (4695/3930348818:ℚ) else (8917/9406962359:ℚ))) (rate := (8917/9406962359:ℚ))
    (children := ∅) (ds := [3,5,7,11,13,19,89,233,269]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s172 : State := (26161,0,18446744073709551616,{47,9781,15607,16381,26161})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n172 : Good 34 s172 := by
  refine Good.node (z := 52322) (H := 1457071) (e := 17)
    (cost := (fun f => if f=47 then (19862/7647326817:ℚ) else if f=15607 then (38753/9677050365:ℚ) else (13579/9892776703:ℚ))) (rate := (13579/9892776703:ℚ))
    (children := {s171}) (ds := [3,5,7,11,13,17,19,181]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n171

abbrev s173 : State := (16381,0,9223372036854775808,{47,103,127,9781,15607,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n173 : Good 35 s173 := by
  refine Good.node (z := 26162) (H := 1000113) (e := 17)
    (cost := (fun f => if f=47 then (14752/5679859257:ℚ) else if f=103 then (25771/2718093140:ℚ) else if f=15607 then (30220/7546266379:ℚ) else (12273/6137187223:ℚ))) (rate := (12273/6137187223:ℚ))
    (children := {s172}) (ds := [3,5,7,11,13,17,19,31,43,181,227]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n172

abbrev s174 : State := (15607,0,4611686018427387904,{47,103,127,8191,9781,15607})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n174 : Good 36 s174 := by
  refine Good.node (z := 16382) (H := 621021) (e := 17)
    (cost := (fun f => if f=103 then (77754/8200792111:ℚ) else if f=127 then (590385/8815489951:ℚ) else if f=8191 then (68229/8941751584:ℚ) else if f=15607 then (37999/9488768231:ℚ) else (6675/2072654239:ℚ))) (rate := (6675/2072654239:ℚ))
    (children := {s173}) (ds := [3,5,7,11,13,17,31]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n173

abbrev s175 : State := (16381,0,1152921504606846976,{47,103,127,1951,9781,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n175 : Good 36 s175 := by
  refine Good.node (z := 16382) (H := 609563) (e := 17)
    (cost := (fun f => if f=103 then (38045/4012644187:ℚ) else if f=127 then (662573/9893384186:ℚ) else if f=1951 then (33001/4120603854:ℚ) else (24952/7604895481:ℚ))) (rate := (24952/7604895481:ℚ))
    (children := ∅) (ds := [3,5,7,11,13,17,19,31,149,181]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s176 : State := (9781,0,576460752303423488,{47,103,127,1951,8191,9781})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n176 : Good 37 s176 := by
  refine Good.node (z := 16382) (H := 444278) (e := 17)
    (cost := (fun f => if f=103 then (51555/5437557382:ℚ) else if f=127 then (421760/6297621117:ℚ) else if f=1951 then (56897/7104330068:ℚ) else if f=8191 then (70566/9248027095:ℚ) else (44620/9911819833:ℚ))) (rate := (44620/9911819833:ℚ))
    (children := {s170,s174,s175}) (ds := [3,5,7,11,13,17,31,53,149]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n170
    · exact n174
    · exact n175

abbrev s177 : State := (274423,0,1267650600228229401496703205376,{127,13183,13723,15607,16381,131071,274423})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n177 : Good 31 s177 := by
  refine Good.node (z := 274424) (H := 8408218) (e := 19)
    (cost := (fun f => if f=127 then (1923/5350236328:ℚ) else if f=15607 then (37121/9269522027:ℚ) else if f=131071 then (4257/8927503645:ℚ) else if f=274423 then (4294/4713485143:ℚ) else (1702/7155392629:ℚ))) (rate := (1702/7155392629:ℚ))
    (children := ∅) (ds := [3,5,7,13,17,19,29,139,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s178 : State := (131071,0,158456325028528675187087900672,{127,13183,13723,15607,16381,34303,131071})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n178 : Good 32 s178 := by
  refine Good.node (z := 274424) (H := 6576435) (e := 19)
    (cost := (fun f => if f=15607 then (15011/3748411819:ℚ) else if f=131071 then (3987/8361277238:ℚ) else (2763/9085343543:ℚ))) (rate := (2763/9085343543:ℚ))
    (children := {s177}) (ds := [3,5,11,13,17,19,29,83,139,233]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n177

abbrev s179 : State := (34303,0,1208925819614629174706176,{127,13183,13723,15607,16381,34303})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n179 : Good 33 s179 := by
  refine Good.node (z := 131072) (H := 4105823) (e := 19)
    (cost := (fun f => if f=15607 then (15823/3951177152:ℚ) else if f=34303 then (28687/3936171956:ℚ) else (1700/3489948669:ℚ))) (rate := (1700/3489948669:ℚ))
    (children := {s178}) (ds := [3,5,7,17,19,29,139,233,263,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n178

abbrev s180 : State := (68071,0,18889465931478580854784,{13183,13723,15607,16381,68071})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n180 : Good 33 s180 := by
  refine Good.node (z := 68072) (H := 2318614) (e := 17)
    (cost := (fun f => if f=15607 then (39035/9747468867:ℚ) else if f=68071 then (6115/6660060473:ℚ) else (6693/7759238383:ℚ))) (rate := (6693/7759238383:ℚ))
    (children := ∅) (ds := [3,5,7,19,29,109,131,139,233,263,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s181 : State := (16381,0,2361183241434822606848,{67,127,13183,13723,15607,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n181 : Good 34 s181 := by
  refine Good.node (z := 68072) (H := 1868948) (e := 17)
    (cost := (fun f => if f=67 then (4207/670427927:ℚ) else if f=15607 then (36221/9044782109:ℚ) else (9453/8833577950:ℚ))) (rate := (9453/8833577950:ℚ))
    (children := {s179,s180}) (ds := [3,5,7,17,19,29,139,181,263,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n179
    · exact n180

abbrev s182 : State := (15607,0,1180591620717411303424,{67,127,8191,13183,13723,15607})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n182 : Good 35 s182 := by
  refine Good.node (z := 16382) (H := 873017) (e := 17)
    (cost := (fun f => if f=67 then (500161/8578261310:ℚ) else if f=8191 then (67516/8848309367:ℚ) else if f=15607 then (5219/1303241701:ℚ) else (4816/2102222517:ℚ))) (rate := (4816/2102222517:ℚ))
    (children := {s181}) (ds := [3,5,7,263,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n181

abbrev s183 : State := (16381,0,295147905179352825856,{67,127,1951,13183,13723,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n183 : Good 35 s183 := by
  refine Good.node (z := 16382) (H := 850541) (e := 17)
    (cost := (fun f => if f=67 then (583056/9999993455:ℚ) else if f=1951 then (22075/2756350723:ℚ) else (1144/486508877:ℚ))) (rate := (1144/486508877:ℚ))
    (children := ∅) (ds := [3,5,7,19,149,181,263,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s184 : State := (13723,0,147573952589676412928,{67,127,1951,8191,13183,13723})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n184 : Good 36 s184 := by
  refine Good.node (z := 16382) (H := 559887) (e := 17)
    (cost := (fun f => if f=67 then (560629/9615347976:ℚ) else if f=1951 then (75153/9383828999:ℚ) else if f=8191 then (63507/8322909874:ℚ) else (17269/4834335612:ℚ))) (rate := (17269/4834335612:ℚ))
    (children := {s182,s183}) (ds := [3,5,7,149,263,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n182
    · exact n183

abbrev s185 : State := (34303,0,604462909807314587353088,{47,13183,15607,16381,18541,34303})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n185 : Good 33 s185 := by
  refine Good.node (z := 34304) (H := 2310021) (e := 17)
    (cost := (fun f => if f=47 then (2655/1022236063:ℚ) else if f=15607 then (1/249711:ℚ) else if f=34303 then (72880/9999937679:ℚ) else (7934/9163849287:ℚ))) (rate := (7934/9163849287:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,23,29,233,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s186 : State := (18541,0,1180591620717411303424,{47,67,13183,15607,16381,18541})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n186 : Good 34 s186 := by
  refine Good.node (z := 34304) (H := 1380463) (e := 17)
    (cost := (fun f => if f=47 then (17318/6667828311:ℚ) else if f=67 then (147268/3969544615:ℚ) else if f=15607 then (14483/3616564410:ℚ) else (13554/9355390903:ℚ))) (rate := (13554/9355390903:ℚ))
    (children := {s185}) (ds := [3,5,7,11,17,19,23,29,181,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n185

abbrev s187 : State := (16381,0,590295810358705651712,{47,67,73,127,13183,15607,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n187 : Good 35 s187 := by
  refine Good.node (z := 18542) (H := 870479) (e := 17)
    (cost := (fun f => if f=47 then (20256/7799025833:ℚ) else if f=67 then (583056/9999993455:ℚ) else if f=73 then (112896/8439088885:ℚ) else if f=127 then (30653/2255756885:ℚ) else if f=15607 then (26509/6619588855:ℚ) else (14761/6424562811:ℚ))) (rate := (14761/6424562811:ℚ))
    (children := {s186}) (ds := [3,5,7,11,17,19,43,181,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n186

abbrev s188 : State := (18541,0,590295810358705651712,{47,67,8191,13183,15607,18541})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n188 : Good 35 s188 := by
  refine Good.node (z := 18542) (H := 749189) (e := 17)
    (cost := (fun f => if f=67 then (430281/7379749429:ℚ) else if f=8191 then (62007/8126327375:ℚ) else if f=15607 then (33694/8413762375:ℚ) else (9909/3711851938:ℚ))) (rate := (9909/3711851938:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,23,29,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s189 : State := (15607,0,295147905179352825856,{47,67,73,127,8191,13183,15607})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n189 : Good 36 s189 := by
  refine Good.node (z := 18542) (H := 586974) (e := 17)
    (cost := (fun f => if f=67 then (384752/6598881551:ℚ) else if f=73 then (112285/8393416014:ℚ) else if f=127 then (131185/9653915362:ℚ) else if f=8191 then (51349/6729543164:ℚ) else if f=15607 then (3982/994349199:ℚ) else (16735/4911496574:ℚ))) (rate := (16735/4911496574:ℚ))
    (children := {s187,s188}) (ds := [3,5,7,11,17,43,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n187
    · exact n188

abbrev s190 : State := (18541,0,147573952589676412928,{47,67,1951,13183,16381,18541})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n190 : Good 35 s190 := by
  refine Good.node (z := 18542) (H := 732577) (e := 17)
    (cost := (fun f => if f=67 then (549939/9432003784:ℚ) else if f=1951 then (42989/5367735505:ℚ) else (1756/643201725:ℚ))) (rate := (1756/643201725:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,23,29,149,181,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s191 : State := (16381,0,73786976294838206464,{47,67,73,127,1951,13183,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n191 : Good 36 s191 := by
  refine Good.node (z := 18542) (H := 577644) (e := 17)
    (cost := (fun f => if f=67 then (1/17151:ℚ) else if f=73 then (110061/8227169786:ℚ) else if f=127 then (80891/5952775589:ℚ) else if f=1951 then (59543/7434717589:ℚ) else (34316/9911198541:ℚ))) (rate := (34316/9911198541:ℚ))
    (children := {s190}) (ds := [3,5,7,11,17,19,43,149,181,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n190

abbrev s192 : State := (13183,0,36893488147419103232,{47,67,73,127,1951,8191,13183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n192 : Good 37 s192 := by
  refine Good.node (z := 16382) (H := 437446) (e := 17)
    (cost := (fun f => if f=67 then (459757/7885292303:ℚ) else if f=73 then (80254/5999066729:ℚ) else if f=127 then (766874/8115316305:ℚ) else if f=1951 then (57021/7119813106:ℚ) else if f=8191 then (61205/8021221228:ℚ) else (19645/4296803509:ℚ))) (rate := (19645/4296803509:ℚ))
    (children := {s184,s189,s191}) (ds := [3,5,7,11,17,149,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n184
    · exact n189
    · exact n191

abbrev s193 : State := (52321,0,37778931862957161709568,{13723,15607,16381,34303,52321})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n193 : Good 32 s193 := by
  refine Good.node (z := 52322) (H := 2099336) (e := 17)
    (cost := (fun f => if f=15607 then (18549/4631889335:ℚ) else if f=34303 then (67511/9263251810:ℚ) else if f=52321 then (10181/8522871382:ℚ) else (5701/5984154412:ℚ))) (rate := (5701/5984154412:ℚ))
    (children := ∅) (ds := [3,5,7,19,89,139,233,269,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s194 : State := (34303,0,18889465931478580854784,{13723,15607,16381,26161,34303})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n194 : Good 33 s194 := by
  refine Good.node (z := 52322) (H := 1452028) (e := 17)
    (cost := (fun f => if f=15607 then (8651/2160249857:ℚ) else if f=34303 then (26705/3664219749:ℚ) else (7767/5638946803:ℚ))) (rate := (7767/5638946803:ℚ))
    (children := {s193}) (ds := [3,5,7,13,19,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n193

abbrev s195 : State := (26161,0,36893488147419103232,{67,13723,15607,16381,26161})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n195 : Good 34 s195 := by
  refine Good.node (z := 34304) (H := 987583) (e := 17)
    (cost := (fun f => if f=15607 then (4364/1089738803:ℚ) else if f=26161 then (318451/8330678156:ℚ) else (12021/5935861556:ℚ))) (rate := (12021/5935861556:ℚ))
    (children := {s194}) (ds := [3,5,7,19,181,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n194

abbrev s196 : State := (16381,0,18446744073709551616,{67,103,127,13723,15607,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n196 : Good 35 s196 := by
  refine Good.node (z := 26162) (H := 773088) (e := 17)
    (cost := (fun f => if f=67 then (203649/3492783998:ℚ) else if f=103 then (49314/5201196889:ℚ) else if f=15607 then (38216/9542955509:ℚ) else (12751/4928816153:ℚ))) (rate := (12751/4928816153:ℚ))
    (children := {s195}) (ds := [3,5,7,19,181,227,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n195

abbrev s197 : State := (15607,0,9223372036854775808,{67,103,127,8191,13723,15607})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n197 : Good 36 s197 := by
  refine Good.node (z := 16382) (H := 525249) (e := 17)
    (cost := (fun f => if f=103 then (85445/9011969576:ℚ) else if f=127 then (644463/9622969928:ℚ) else if f=8191 then (5563/729058962:ℚ) else if f=13723 then (10135/2661694217:ℚ) else if f=15607 then (31323/7821697633:ℚ) else (259977/4458865525:ℚ))) (rate := (10135/2661694217:ℚ))
    (children := {s196}) (ds := [3,5,7,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n196

abbrev s198 : State := (16381,0,2305843009213693952,{67,103,127,1951,13723,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n198 : Good 36 s198 := by
  refine Good.node (z := 16382) (H := 517029) (e := 17)
    (cost := (fun f => if f=67 then (173583/2977122031:ℚ) else if f=103 then (51067/5386087548:ℚ) else if f=127 then (665667/9939583066:ℚ) else if f=1951 then (77962/9734569171:ℚ) else (25754/6657769517:ℚ))) (rate := (25754/6657769517:ℚ))
    (children := ∅) (ds := [3,5,7,149,181,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s199 : State := (13723,0,1152921504606846976,{67,103,127,1951,8191,13723})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n199 : Good 37 s199 := by
  refine Good.node (z := 16382) (H := 393015) (e := 17)
    (cost := (fun f => if f=103 then (31993/3374333701:ℚ) else if f=127 then (181155/2704963849:ℚ) else if f=1951 then (7756/968437423:ℚ) else if f=8191 then (7973/1044901509:ℚ) else if f=13723 then (30497/5992873927:ℚ) else (440167/7549304214:ℚ))) (rate := (30497/5992873927:ℚ))
    (children := {s197,s198}) (ds := [3,5,7,37,149,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n197
    · exact n198

abbrev s200 : State := (18541,0,9223372036854775808,{47,67,103,15607,16381,18541})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n200 : Good 35 s200 := by
  refine Good.node (z := 18542) (H := 674384) (e := 17)
    (cost := (fun f => if f=67 then (381857/6549229406:ℚ) else if f=103 then (90901/9587419364:ℚ) else if f=15607 then (35804/8940652569:ℚ) else (4142/1396647187:ℚ))) (rate := (4142/1396647187:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,23,29,181]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s201 : State := (16381,0,4611686018427387904,{47,67,73,103,127,15607,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n201 : Good 36 s201 := by
  refine Good.node (z := 18542) (H := 543997) (e := 17)
    (cost := (fun f => if f=67 then (205221/3519745370:ℚ) else if f=73 then (106963/7995591204:ℚ) else if f=103 then (44516/4695147021:ℚ) else if f=127 then (272372/4066994637:ℚ) else if f=15607 then (39975/9982197118:ℚ) else (25620/6968588693:ℚ))) (rate := (25620/6968588693:ℚ))
    (children := {s200}) (ds := [3,5,7,11,17,19,181]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n200

abbrev s202 : State := (15607,0,2305843009213693952,{47,67,73,103,127,8191,15607})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n202 : Good 37 s202 := by
  refine Good.node (z := 16382) (H := 417874) (e := 17)
    (cost := (fun f => if f=67 then (334745/5741211489:ℚ) else if f=73 then (116515/8709612727:ℚ) else if f=103 then (37705/3976784047:ℚ) else if f=127 then (630913/6676531684:ℚ) else if f=8191 then (1563/204838964:ℚ) else (36456/7616989025:ℚ))) (rate := (36456/7616989025:ℚ))
    (children := {s201}) (ds := [3,5,7,11,17]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n201

abbrev s203 : State := (16381,0,576460752303423488,{47,67,73,103,127,1951,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n203 : Good 37 s203 := by
  refine Good.node (z := 16382) (H := 413124) (e := 17)
    (cost := (fun f => if f=67 then (375655/6442858904:ℚ) else if f=73 then (48683/3639102930:ℚ) else if f=103 then (41839/4412801157:ℚ) else if f=127 then (687683/7277290741:ℚ) else if f=1951 then (42213/5270841814:ℚ) else (48100/9935608099:ℚ))) (rate := (48100/9935608099:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,149,181]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s204 : State := (8191,0,288230376151711744,{47,67,73,103,127,1951,8191})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n204 : Good 38 s204 := by
  refine Good.node (z := 16382) (H := 336094) (e := 17)
    (cost := (fun f => if f=67 then (331627/5687734675:ℚ) else if f=73 then (94855/7090506082:ℚ) else if f=103 then (28964/3054862035:ℚ) else if f=127 then (219733/2325287854:ℚ) else if f=1951 then (62059/7748872879:ℚ) else if f=8191 then (56067/7347860614:ℚ) else (19861/3337571533:ℚ))) (rate := (19861/3337571533:ℚ))
    (children := {s165,s176,s192,s199,s202,s203}) (ds := [3,5,7,11,17,37,53,149]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n165
    · exact n176
    · exact n192
    · exact n199
    · exact n202
    · exact n203

abbrev s205 : State := (13183,0,576460752303423488,{47,67,127,1951,9343,13183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n205 : Good 37 s205 := by
  refine Good.node (z := 13184) (H := 375225) (e := 17)
    (cost := (fun f => if f=67 then (1/17151:ℚ) else if f=1951 then (1281558/9999997073:ℚ) else (28171/5285217629:ℚ))) (rate := (28171/5285217629:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,41,43,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s206 : State := (9343,0,4503599627370496,{47,67,103,127,1951,9343})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n206 : Good 38 s206 := by
  refine Good.node (z := 13184) (H := 292111) (e := 17)
    (cost := (fun f => if f=67 then (104287/1788626336:ℚ) else if f=103 then (6625/698745371:ℚ) else if f=127 then (583682/8715402335:ℚ) else if f=1951 then (972617/7589330448:ℚ) else (27865/4069822543:ℚ))) (rate := (27865/4069822543:ℚ))
    (children := {s205}) (ds := [3,5,7,11,17,37,41,53]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n205

abbrev s207 : State := (9781,0,70368744177664,{47,103,127,1951,9781})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n207 : Good 38 s207 := by
  refine Good.node (z := 9782) (H := 259271) (e := 17)
    (cost := (fun f => if f=103 then (904975/5964690222:ℚ) else if f=1951 then (1050060/8193618179:ℚ) else (75647/9806498808:ℚ))) (rate := (75647/9806498808:ℚ))
    (children := ∅) (ds := [3,5,7,11,13,17,31,43,53]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s208 : State := (13723,0,18014398509481984,{67,127,1951,13183,13723})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n208 : Good 37 s208 := by
  refine Good.node (z := 13724) (H := 299346) (e := 17)
    (cost := (fun f => if f=67 then (514465/8823589209:ℚ) else if f=1951 then (822074/6414643419:ℚ) else (66276/9919694579:ℚ))) (rate := (66276/9919694579:ℚ))
    (children := ∅) (ds := [3,5,7,263,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s209 : State := (13183,0,4503599627370496,{47,67,73,127,1951,13183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n209 : Good 38 s209 := by
  refine Good.node (z := 13724) (H := 267739) (e := 17)
    (cost := (fun f => if f=67 then (308857/5297206400:ℚ) else if f=73 then (132410/9897779853:ℚ) else if f=127 then (595081/6297345515:ℚ) else if f=1951 then (742898/5796833093:ℚ) else (50540/6765739243:ℚ))) (rate := (50540/6765739243:ℚ))
    (children := {s208}) (ds := [3,5,7,11,17,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n208

abbrev s210 : State := (13723,0,140737488355328,{67,103,127,1951,13723})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n210 : Good 38 s210 := by
  refine Good.node (z := 13724) (H := 239055) (e := 17)
    (cost := (fun f => if f=103 then (43110/4546854791:ℚ) else if f=127 then (128952/1925480933:ℚ) else if f=1951 then (638872/4985118213:ℚ) else if f=13723 then (16376/1957374151:ℚ) else (118775/2037110023:ℚ))) (rate := (16376/1957374151:ℚ))
    (children := ∅) (ds := [3,5,7,37,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s211 : State := (1951,0,35184372088832,{47,67,73,103,127,1951})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n211 : Good 39 s211 := by
  refine Good.node (z := 13724) (H := 222559) (e := 17)
    (cost := (fun f => if f=67 then (583056/9999993455:ℚ) else if f=73 then (86364/6455795347:ℚ) else if f=103 then (16615/1752400646:ℚ) else if f=127 then (343753/3637708833:ℚ) else if f=1951 then (1148688/8963212457:ℚ) else (81523/9071797889:ℚ))) (rate := (81523/9071797889:ℚ))
    (children := {s3,s204,s206,s207,s209,s210}) (ds := [3,5,7,11,17,23,31,37,47,53]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n3
    · exact n204
    · exact n206
    · exact n207
    · exact n209
    · exact n210

abbrev s212 : State := (16381,0,37778931862957161709568,{127,2143,9343,11467,13183,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n212 : Good 34 s212 := by
  refine Good.node (z := 16382) (H := 2374368) (e := 17)
    (cost := (fun _ => (6756/8020611697:ℚ))) (rate := (6756/8020611697:ℚ))
    (children := ∅) (ds := [3,5,7,17,19,29,41,83,113,181,233,263,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s213 : State := (13183,0,18889465931478580854784,{127,2143,8191,9343,11467,13183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n213 : Good 35 s213 := by
  refine Good.node (z := 16382) (H := 969401) (e := 17)
    (cost := (fun f => if f=8191 then (67424/8836252301:ℚ) else (20261/9820506647:ℚ))) (rate := (20261/9820506647:ℚ))
    (children := {s212}) (ds := [3,5,7,17,19,41,83,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n212

abbrev s214 : State := (16381,0,295147905179352825856,{103,127,2143,9343,11467,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n214 : Good 35 s214 := by
  refine Good.node (z := 16382) (H := 847725) (e := 17)
    (cost := (fun f => if f=103 then (89820/9473405209:ℚ) else if f=127 then (439286/6559315223:ℚ) else (1840/779906071:ℚ))) (rate := (1840/779906071:ℚ))
    (children := ∅) (ds := [3,5,7,17,19,41,83,181]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s215 : State := (11467,0,147573952589676412928,{103,127,2143,8191,9343,11467})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n215 : Good 36 s215 := by
  refine Good.node (z := 16382) (H := 558665) (e := 17)
    (cost := (fun f => if f=103 then (55953/5901418855:ℚ) else if f=127 then (533903/7972114014:ℚ) else if f=8191 then (53567/7020223164:ℚ) else (22233/6210388301:ℚ))) (rate := (22233/6210388301:ℚ))
    (children := {s213,s214}) (ds := [3,5,7,17,19,41,83]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n213
    · exact n214

abbrev s216 : State := (16381,0,18889465931478580854784,{47,2143,9343,13183,15493,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n216 : Good 34 s216 := by
  refine Good.node (z := 16382) (H := 1543805) (e := 17)
    (cost := (fun f => if f=47 then (7670/2953126399:ℚ) else (235/181396968:ℚ))) (rate := (235/181396968:ℚ))
    (children := ∅) (ds := [3,5,7,11,13,17,19,41,181,263,331]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s217 : State := (15493,0,9444732965739290427392,{47,2143,8191,9343,13183,15493})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n217 : Good 35 s217 := by
  refine Good.node (z := 16382) (H := 794827) (e := 17)
    (cost := (fun f => if f=47 then (13523/5206666015:ℚ) else if f=8191 then (59391/7783487504:ℚ) else (23615/9384907929:ℚ))) (rate := (23615/9384907929:ℚ))
    (children := {s216}) (ds := [3,5,7,11,17,19,41,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n216

abbrev s218 : State := (16381,0,9444732965739290427392,{47,61,127,2143,9343,13183,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n218 : Good 35 s218 := by
  refine Good.node (z := 16382) (H := 850657) (e := 17)
    (cost := (fun f => if f=47 then (23153/8914437458:ℚ) else if f=61 then (640409/9999986534:ℚ) else (14729/6264656055:ℚ))) (rate := (14729/6264656055:ℚ))
    (children := ∅) (ds := [3,5,7,11,13,17,19,41,43,181,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s219 : State := (13183,0,4722366482869645213696,{47,61,127,2143,8191,9343,13183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n219 : Good 36 s219 := by
  refine Good.node (z := 16382) (H := 577893) (e := 17)
    (cost := (fun f => if f=61 then (640409/9999986534:ℚ) else if f=8191 then (41498/5438520379:ℚ) else (15190/4389089707:ℚ))) (rate := (15190/4389089707:ℚ))
    (children := {s217,s218}) (ds := [3,5,7,11,17,19,41,43,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n217
    · exact n218

abbrev s220 : State := (15493,0,73786976294838206464,{47,103,2143,8191,9343,15493})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n220 : Good 36 s220 := by
  refine Good.node (z := 15494) (H := 495900) (e := 17)
    (cost := (fun f => if f=103 then (6219/655924148:ℚ) else if f=8191 then (1/8190:ℚ) else (8193/2031450238:ℚ))) (rate := (8193/2031450238:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,41]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s221 : State := (16381,0,73786976294838206464,{47,61,103,127,2143,9343,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n221 : Good 36 s221 := by
  refine Good.node (z := 16382) (H := 536189) (e := 17)
    (cost := (fun f => if f=61 then (395559/6176653784:ℚ) else if f=103 then (34747/3664800828:ℚ) else if f=127 then (349785/5222907344:ℚ) else (22706/6087342291:ℚ))) (rate := (22706/6087342291:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,41,181]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s222 : State := (9343,0,36893488147419103232,{47,61,103,127,2143,8191,9343})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n222 : Good 37 s222 := by
  refine Good.node (z := 16382) (H := 413252) (e := 17)
    (cost := (fun f => if f=61 then (260411/4066317763:ℚ) else if f=103 then (83725/8830559444:ℚ) else if f=127 then (515979/7704477058:ℚ) else if f=8191 then (65857/8630889067:ℚ) else (42207/8721042464:ℚ))) (rate := (42207/8721042464:ℚ))
    (children := {s215,s219,s220,s221}) (ds := [3,5,7,11,17,19,41,53]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact n215
    · exact n219
    · exact n220
    · exact n221

abbrev s223 : State := (16381,0,295147905179352825856,{73,127,2143,11467,13183,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n223 : Good 35 s223 := by
  refine Good.node (z := 16382) (H := 670545) (e := 17)
    (cost := (fun f => if f=73 then (106013/7924577744:ℚ) else if f=127 then (44335/469167749:ℚ) else (2297/770119778:ℚ))) (rate := (2297/770119778:ℚ))
    (children := ∅) (ds := [3,5,7,17,19,83,181,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s224 : State := (13183,0,147573952589676412928,{73,127,2143,8191,11467,13183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n224 : Good 36 s224 := by
  refine Good.node (z := 16382) (H := 475815) (e := 17)
    (cost := (fun f => if f=73 then (112724/8426231713:ℚ) else if f=127 then (478036/5058736305:ℚ) else if f=8191 then (76303/9999889664:ℚ) else (36459/8673851275:ℚ))) (rate := (36459/8673851275:ℚ))
    (children := {s223}) (ds := [3,5,7,17,19,83,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n223

abbrev s225 : State := (11467,0,1152921504606846976,{73,103,127,2143,8191,11467})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n225 : Good 37 s225 := by
  refine Good.node (z := 13184) (H := 349651) (e := 17)
    (cost := (fun f => if f=73 then (133063/9946592311:ℚ) else if f=103 then (13512/1425124151:ℚ) else if f=127 then (845366/8945944813:ℚ) else if f=8191 then (749173/6135726867:ℚ) else (53489/9351214320:ℚ))) (rate := (53489/9351214320:ℚ))
    (children := {s224}) (ds := [3,5,7,11,17,19]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n224

abbrev s226 : State := (15493,0,295147905179352825856,{2143,8191,13183,13723,15493})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n226 : Good 35 s226 := by
  refine Good.node (z := 15494) (H := 562615) (e := 17)
    (cost := (fun f => if f=8191 then (1/8190:ℚ) else (22643/6369634381:ℚ))) (rate := (22643/6369634381:ℚ))
    (children := ∅) (ds := [3,5,7,19,41,263,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s227 : State := (16381,0,295147905179352825856,{61,127,2143,13183,13723,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n227 : Good 35 s227 := by
  refine Good.node (z := 16382) (H := 611750) (e := 17)
    (cost := (fun f => if f=61 then (400631/6255853062:ℚ) else (27235/8330491911:ℚ))) (rate := (27235/8330491911:ℚ))
    (children := ∅) (ds := [3,5,7,19,181,263,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s228 : State := (13723,0,147573952589676412928,{61,127,2143,8191,13183,13723})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n228 : Good 36 s228 := by
  refine Good.node (z := 16382) (H := 445438) (e := 17)
    (cost := (fun f => if f=61 then (1/15615:ℚ) else if f=8191 then (55691/7298583994:ℚ) else (25976/5785335699:ℚ))) (rate := (25976/5785335699:ℚ))
    (children := {s226,s227}) (ds := [3,5,7,19,263,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n226
    · exact n227

abbrev s229 : State := (15493,0,73786976294838206464,{47,73,2143,8191,13183,15493})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n229 : Good 36 s229 := by
  refine Good.node (z := 15494) (H := 429515) (e := 17)
    (cost := (fun f => if f=73 then (19895/1487171143:ℚ) else if f=8191 then (1033886/8467526337:ℚ) else (19269/4138152632:ℚ))) (rate := (19269/4138152632:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,41,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s230 : State := (16381,0,73786976294838206464,{47,61,73,127,2143,13183,16381})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n230 : Good 36 s230 := by
  refine Good.node (z := 16382) (H := 465474) (e := 17)
    (cost := (fun f => if f=61 then (519265/8108322974:ℚ) else if f=73 then (22880/1710302879:ℚ) else if f=127 then (922683/9764139080:ℚ) else (4293/999137788:ℚ))) (rate := (4293/999137788:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,19,181,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s231 : State := (13183,0,36893488147419103232,{47,61,73,127,2143,8191,13183})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n231 : Good 37 s231 := by
  refine Good.node (z := 16382) (H := 369939) (e := 17)
    (cost := (fun f => if f=61 then (368251/5750239364:ℚ) else if f=73 then (66073/4939022806:ℚ) else if f=127 then (84965/899127953:ℚ) else if f=8191 then (63301/8295912496:ℚ) else (48329/8939366738:ℚ))) (rate := (48329/8939366738:ℚ))
    (children := {s228,s229,s230}) (ds := [3,5,7,11,17,19,263]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n228
    · exact n229
    · exact n230

abbrev s232 : State := (13723,0,1152921504606846976,{61,103,127,2143,8191,13723})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n232 : Good 37 s232 := by
  refine Good.node (z := 13724) (H := 332967) (e := 17)
    (cost := (fun f => if f=61 then (273961/4277901013:ℚ) else if f=103 then (112753/9895217988:ℚ) else if f=127 then (373670/5743652653:ℚ) else if f=8191 then (933311/7643817089:ℚ) else (54888/9137918885:ℚ))) (rate := (54888/9137918885:ℚ))
    (children := ∅) (ds := [3,5,7,19,311]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s233 : State := (8191,0,288230376151711744,{47,61,73,103,127,2143,8191})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n233 : Good 38 s233 := by
  refine Good.node (z := 13724) (H := 294769) (e := 17)
    (cost := (fun f => if f=61 then (403369/6298606928:ℚ) else if f=73 then (421348/9840679561:ℚ) else if f=103 then (94879/8326593369:ℚ) else if f=127 then (73909/1136049520:ℚ) else if f=8191 then (245425/2010030749:ℚ) else (63967/9427712250:ℚ))) (rate := (63967/9427712250:ℚ))
    (children := {s222,s225,s231,s232}) (ds := [3,5,7,11,17,19,53]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact n222
    · exact n225
    · exact n231
    · exact n232

abbrev s234 : State := (11467,0,18014398509481984,{103,127,2143,9343,11467})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n234 : Good 37 s234 := by
  refine Good.node (z := 11468) (H := 298957) (e := 17)
    (cost := (fun f => if f=103 then (1162343/7661002711:ℚ) else (66145/9887222216:ℚ))) (rate := (66145/9887222216:ℚ))
    (children := ∅) (ds := [3,5,7,17,19,41]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s235 : State := (9343,0,4503599627370496,{47,61,103,127,2143,9343})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n235 : Good 38 s235 := by
  refine Good.node (z := 11468) (H := 257587) (e := 17)
    (cost := (fun f => if f=61 then (500675/7818040121:ℚ) else if f=103 then (1497235/9868275881:ℚ) else if f=127 then (524546/8062755973:ℚ) else (71156/9164394691:ℚ))) (rate := (71156/9164394691:ℚ))
    (children := {s234}) (ds := [3,5,7,11,17,41,53]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n234

abbrev s236 : State := (2143,0,35184372088832,{47,61,73,103,127,2143})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n236 : Good 39 s236 := by
  refine Good.node (z := 9344) (H := 201940) (e := 17)
    (cost := (fun f => if f=61 then (195758/3056761169:ℚ) else if f=73 then (125689/2935495540:ℚ) else if f=103 then (330103/2175708872:ℚ) else if f=127 then (415019/6379224924:ℚ) else if f=2143 then (31559/3186496446:ℚ) else (693621/6283495580:ℚ))) (rate := (31559/3186496446:ℚ))
    (children := {s233,s235}) (ds := [3,5,7,17,31,37,53]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n233
    · exact n235

abbrev s237 : State := (8191,0,9007199254740992,{47,61,67,73,103,127,8191})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n237 : Good 39 s237 := by
  refine Good.node (z := 8192) (H := 131044) (e := 17)
    (cost := (fun f => if f=61 then (142846/2230540287:ℚ) else if f=67 then (59512/1020690309:ℚ) else if f=73 then (1925697/8994930679:ℚ) else if f=103 then (1508169/9940341874:ℚ) else if f=127 then (13283/204171965:ℚ) else if f=8191 then (405565/3321577346:ℚ) else (333025/3016865284:ℚ))) (rate := (136771/8961441033:ℚ))
    (children := ∅) (ds := [3,5,7,53]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s238 : State := (127,0,1099511627776,{47,61,67,73,103,127})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n238 : Good 40 s238 := by
  refine Good.node (z := 8192) (H := 104017) (e := 17)
    (cost := (fun f => if f=61 then (378793/5914852676:ℚ) else if f=67 then (152011/2607140658:ℚ) else if f=73 then (1935571/9041052136:ℚ) else if f=103 then (946166/6236180099:ℚ) else if f=127 then (359548/5526584487:ℚ) else (991953/8986077838:ℚ))) (rate := (117409/6106207228:ℚ))
    (children := {s0,s1,s2,s211,s236,s237}) (ds := [3,5,7,11,17,23,31,37,53]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · exact n1
    · exact n2
    · exact n211
    · exact n236
    · exact n237

abbrev s239 : State := (487,0,68719476736,{47,67,73,103,487})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n239 : Good 40 s239 := by
  refine Good.node (z := 488) (H := 13371) (e := 13)
    (cost := (fun f => if f=67 then (2469578/2644918035:ℚ) else if f=73 then (63453/296388961:ℚ) else if f=103 then (1/411:ℚ) else if f=487 then (1264448/8452834817:ℚ) else (1/375:ℚ))) (rate := (1264448/8452834817:ℚ))
    (children := ∅) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s240 : State := (103,0,8589934592,{47,61,67,73,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n240 : Good 41 s240 := by
  refine Good.node (z := 488) (H := 10267) (e := 13)
    (cost := (fun f => if f=61 then (2973035/2898709124:ℚ) else if f=67 then (7515569/8049174384:ℚ) else if f=73 then (884189/4130046811:ℚ) else if f=103 then (5274160/2167679759:ℚ) else (13896119/5211044624:ℚ))) (rate := (1375572/7060811027:ℚ))
    (children := {s238,s239}) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n238
    · exact n239

abbrev s241 : State := (127,0,137438953472,{13,47,61,67,73,127})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n241 : Good 41 s241 := by
  refine Good.node (z := 128) (H := 9463) (e := 13)
    (cost := (fun f => if f=47 then (11468369/4300638373:ℚ) else if f=61 then (11614196/2822249627:ℚ) else if f=67 then (843287/903160376:ℚ) else if f=73 then (1444292/6746287883:ℚ) else if f=127 then (1531024/7243274517:ℚ) else (11986852/9961074007:ℚ))) (rate := (1531024/7243274517:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s242 : State := (73,0,1073741824,{13,47,61,67,73})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n242 : Good 42 s242 := by
  refine Good.node (z := 128) (H := 4919) (e := 13)
    (cost := (fun f => if f=47 then (16429470/6161051243:ℚ) else if f=61 then (41056765/9976793888:ℚ) else if f=67 then (319166/341826785:ℚ) else if f=73 then (2898281/7126872943:ℚ) else (418660/347906459:ℚ))) (rate := (2898281/7126872943:ℚ))
    (children := {s240,s241}) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n240
    · exact n241

abbrev s243 : State := (127,0,549755813888,{37,47,61,67,103,127})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n243 : Good 41 s243 := by
  refine Good.node (z := 128) (H := 6915) (e := 13)
    (cost := (fun f => if f=47 then (21829461/8186047871:ℚ) else if f=61 then (24882334/6046407161:ℚ) else if f=67 then (8424777/9022936145:ℚ) else if f=103 then (13864630/5698362929:ℚ) else (1176194/4066102655:ℚ))) (rate := (1176194/4066102655:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s244 : State := (103,0,4294967296,{37,47,61,67,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n244 : Good 42 s244 := by
  refine Good.node (z := 128) (H := 4062) (e := 13)
    (cost := (fun f => if f=47 then (20829775/7811165623:ℚ) else if f=61 then (22440338/5453002131:ℚ) else if f=67 then (9212525/9866614232:ℚ) else if f=103 then (7754207/3186979075:ℚ) else (3374693/6852314129:ℚ))) (rate := (3374693/6852314129:ℚ))
    (children := {s243}) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n243

abbrev s245 : State := (67,0,536870912,{13,37,47,61,67})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n245 : Good 43 s245 := by
  refine Good.node (z := 104) (H := 2852) (e := 7)
    (cost := (fun f => if f=37 then (2060631/2937429473:ℚ) else if f=47 then (7361511/2760566621:ℚ) else if f=61 then (19496087/4737549138:ℚ) else if f=67 then (7784818/8337540065:ℚ) else (11298868/9389359265:ℚ))) (rate := (2060631/2937429473:ℚ))
    (children := {s242,s244}) (ds := [3,5,7,11,31]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n242
    · exact n244

abbrev s246 : State := (487,0,35184372088832,{47,73,103,127,271,487})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n246 : Good 39 s246 := by
  refine Good.node (z := 488) (H := 10008) (e := 13)
    (cost := (fun f => if f=47 then (1/375:ℚ) else if f=73 then (1963649/9172204424:ℚ) else if f=103 then (11323109/4653797795:ℚ) else if f=271 then (34843329/9407698825:ℚ) else (1997619/9995086568:ℚ))) (rate := (1997619/9995086568:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s247 : State := (271,0,4398046511104,{47,61,73,103,127,271})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n247 : Good 40 s247 := by
  refine Good.node (z := 488) (H := 8319) (e := 13)
    (cost := (fun f => if f=47 then (20592904/7722338997:ℚ) else if f=61 then (4968481/4844268966:ℚ) else if f=103 then (3522357/1447688726:ℚ) else if f=271 then (28601255/7722338847:ℚ) else (2089627/8690758659:ℚ))) (rate := (2089627/8690758659:ℚ))
    (children := {s246}) (ds := [3,5,7,11,17,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n246

abbrev s248 : State := (127,0,274877906944,{17,47,61,73,103,127})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n248 : Good 41 s248 := by
  refine Good.node (z := 272) (H := 6389) (e := 13)
    (cost := (fun f => if f=17 then (8332644/4524625687:ℚ) else if f=47 then (11180688/4192757995:ℚ) else if f=61 then (11381233/2765639618:ℚ) else if f=103 then (11668947/4795937216:ℚ) else (726197/2319473197:ℚ))) (rate := (726197/2319473197:ℚ))
    (children := {s247}) (ds := [3,5,7,11,17,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n247

abbrev s249 : State := (103,0,2147483648,{17,47,61,73,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n249 : Good 42 s249 := by
  refine Good.node (z := 128) (H := 3856) (e := 13)
    (cost := (fun f => if f=47 then (23714331/8892874114:ℚ) else if f=61 then (15911183/3866417468:ℚ) else if f=73 then (913603/1760969773:ℚ) else if f=103 then (20888599/8585214183:ℚ) else (28640129/3866417414:ℚ))) (rate := (913603/1760969773:ℚ))
    (children := {s248}) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n248

abbrev s250 : State := (127,0,34359738368,{13,17,47,61,73,127})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n250 : Good 42 s250 := by
  refine Good.node (z := 128) (H := 3982) (e := 13)
    (cost := (fun f => if f=13 then (6221947/5170437939:ℚ) else if f=17 then (50106750/6764411249:ℚ) else if f=47 then (7721154/2895432745:ℚ) else if f=61 then (36122960/8777879269:ℚ) else (1229723/2447763623:ℚ))) (rate := (1229723/2447763623:ℚ))
    (children := ∅) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s251 : State := (73,0,268435456,{13,17,47,61,73})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n251 : Good 43 s251 := by
  refine Good.node (z := 128) (H := 2750) (e := 13)
    (cost := (fun f => if f=17 then (62471875/8433703124:ℚ) else if f=47 then (15999256/5999720989:ℚ) else if f=61 then (3040969/738955466:ℚ) else if f=73 then (1979786/2721215829:ℚ) else (11987051/9961239337:ℚ))) (rate := (1979786/2721215829:ℚ))
    (children := {s249,s250}) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n249
    · exact n250

abbrev s252 : State := (127,0,137438953472,{17,37,47,61,103,127})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n252 : Good 42 s252 := by
  refine Good.node (z := 128) (H := 3454) (e := 13)
    (cost := (fun f => if f=17 then (70704167/9545062542:ℚ) else if f=47 then (8484500/3181687499:ℚ) else if f=61 then (31111284/7560042011:ℚ) else if f=103 then (21007199/8633958780:ℚ) else (2804656/4842238553:ℚ))) (rate := (2804656/4842238553:ℚ))
    (children := ∅) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s253 : State := (103,0,1073741824,{17,37,47,61,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n253 : Good 43 s253 := by
  refine Good.node (z := 128) (H := 2463) (e := 13)
    (cost := (fun f => if f=37 then (3096271/3811509587:ℚ) else if f=47 then (13117811/4919179113:ℚ) else if f=61 then (17360417/4218581329:ℚ) else if f=103 then (6986857/2871598223:ℚ) else (1/135:ℚ))) (rate := (3096271/3811509587:ℚ))
    (children := {s252}) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n252

abbrev s254 : State := (61,0,134217728,{13,17,37,47,61})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n254 : Good 44 s254 := by
  refine Good.node (z := 104) (H := 1965) (e := 7)
    (cost := (fun f => if f=17 then (65718748/8872030977:ℚ) else if f=37 then (4585397/4502859841:ℚ) else if f=47 then (21414069/8030275871:ℚ) else if f=61 then (15734939/3823590168:ℚ) else (3464269/2878807522:ℚ))) (rate := (4585397/4502859841:ℚ))
    (children := {s245,s251,s253}) (ds := [3,5,7,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n245
    · exact n251
    · exact n253

abbrev s255 : State := (127,0,549755813888,{31,47,67,73,103,127})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n255 : Good 41 s255 := by
  refine Good.node (z := 128) (H := 5857) (e := 13)
    (cost := (fun f => if f=31 then (4113547/2036205764:ℚ) else if f=47 then (26415904/9905963991:ℚ) else if f=67 then (4485367/4803828050:ℚ) else if f=103 then (15516939/6377461921:ℚ) else (2376179/6957452089:ℚ))) (rate := (2376179/6957452089:ℚ))
    (children := ∅) (ds := [3,5,7,11,13,17,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s256 : State := (103,0,4294967296,{31,47,67,73,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n256 : Good 42 s256 := by
  refine Good.node (z := 128) (H := 3636) (e := 13)
    (cost := (fun f => if f=47 then (21607104/8102663983:ℚ) else if f=67 then (7819331/8374503494:ℚ) else if f=73 then (4994383/9077291076:ℚ) else if f=103 then (17220837/7077764005:ℚ) else (1761140/871764299:ℚ))) (rate := (4994383/9077291076:ℚ))
    (children := {s255}) (ds := [3,5,7,11,13,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n255

abbrev s257 : State := (73,0,536870912,{13,31,47,67,73})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n257 : Good 43 s257 := by
  refine Good.node (z := 104) (H := 2637) (e := 7)
    (cost := (fun f => if f=31 then (7740591/3831592534:ℚ) else if f=47 then (8898545/3336954369:ℚ) else if f=67 then (8843875/9471790047:ℚ) else if f=73 then (5400317/7117617760:ℚ) else (7149575/5941296818:ℚ))) (rate := (5400317/7117617760:ℚ))
    (children := {s256}) (ds := [3,5,7,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n256

abbrev s258 : State := (103,0,2147483648,{31,37,47,67,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n258 : Good 43 s258 := by
  refine Good.node (z := 104) (H := 2373) (e := 7)
    (cost := (fun f => if f=37 then (5777531/6852151707:ℚ) else if f=47 then (7758434/2909412749:ℚ) else if f=67 then (4154163/4449108542:ℚ) else if f=103 then (7735219/3179175001:ℚ) else (533291/263979044:ℚ))) (rate := (5777531/6852151707:ℚ))
    (children := ∅) (ds := [3,5,7,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s259 : State := (67,0,268435456,{13,31,37,47,67})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n259 : Good 44 s259 := by
  refine Good.node (z := 104) (H := 1908) (e := 7)
    (cost := (fun f => if f=13 then (4368164/3629944277:ℚ) else if f=31 then (17902260/8861618687:ℚ) else if f=47 then (23444737/8791776365:ℚ) else (1975013/1883174885:ℚ))) (rate := (1975013/1883174885:ℚ))
    (children := {s257,s258}) (ds := [3,5,7,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n257
    · exact n258

abbrev s260 : State := (103,0,1073741824,{17,31,47,73,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n260 : Good 43 s260 := by
  refine Good.node (z := 104) (H := 2303) (e := 7)
    (cost := (fun f => if f=31 then (15805220/7823583893:ℚ) else if f=47 then (10987254/4120220239:ℚ) else if f=73 then (5352421/6160636537:ℚ) else if f=103 then (23812825/9787071047:ℚ) else (74074074/9999999989:ℚ))) (rate := (5352421/6160636537:ℚ))
    (children := ∅) (ds := [3,5,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s261 : State := (73,0,134217728,{13,17,31,47,73})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n261 : Good 44 s261 := by
  refine Good.node (z := 104) (H := 1862) (e := 7)
    (cost := (fun f => if f=17 then (34063879/4598623663:ℚ) else if f=31 then (19102911/9455940893:ℚ) else if f=47 then (1905959/714734623:ℚ) else if f=73 then (3263489/3036676491:ℚ) else (11093263/9218501516:ℚ))) (rate := (3263489/3036676491:ℚ))
    (children := {s260}) (ds := [3,5,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n260

abbrev s262 : State := (47,0,67108864,{13,17,31,37,47})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n262 : Good 45 s262 := by
  refine Good.node (z := 74) (H := 1471) (e := 7)
    (cost := (fun f => if f=17 then (43301670/5845725439:ℚ) else if f=31 then (2654509/1313981950:ℚ) else if f=37 then (13423429/9866220288:ℚ) else if f=47 then (17368407/6513152603:ℚ) else (76170886/3884715185:ℚ))) (rate := (13423429/9866220288:ℚ))
    (children := {s254,s259,s261}) (ds := [3,5,7,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n254
    · exact n259
    · exact n261

abbrev s263 : State := (127,1,68719476736,{61,67,73,103,127})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n263 : Good 41 s263 := by
  refine Good.node (z := 128) (H := 4593) (e := 13)
    (cost := (fun f => if f=61 then (40240822/9778519741:ℚ) else if f=67 then (7032354/7531651103:ℚ) else if f=103 then (23492689/9655495177:ℚ) else (2070339/4753498316:ℚ))) (rate := (28112169/2670656054:ℚ))
    (children := ∅) (ds := [3,5,7,11,17,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s264 : State := (103,1,536870912,{61,67,73,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n264 : Good 42 s264 := by
  refine Good.node (z := 128) (H := 3060) (e := 13)
    (cost := (fun f => if f=67 then (8025869/8595705693:ℚ) else if f=73 then (1782512/2726352077:ℚ) else if f=103 then (6740506/2770347959:ℚ) else (38002700/9234656089:ℚ))) (rate := (98627091/9369573640:ℚ))
    (children := {s263}) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n263

abbrev s265 : State := (127,1,8589934592,{13,61,67,73,127})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n265 : Good 42 s265 := by
  refine Good.node (z := 128) (H := 3208) (e := 13)
    (cost := (fun f => if f=13 then (8598436/7145300301:ℚ) else if f=61 then (38462377/9346357604:ℚ) else if f=67 then (5802694/6214685273:ℚ) else (1420513/2277792574:ℚ))) (rate := (62593667/5946398364:ℚ))
    (children := ∅) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s266 : State := (73,1,67108864,{13,61,67,73})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n266 : Good 43 s266 := by
  refine Good.node (z := 128) (H := 2323) (e := 13)
    (cost := (fun f => if f=61 then (39066111/9493064957:ℚ) else if f=67 then (5453332/5840518519:ℚ) else if f=73 then (2044157/2373266273:ℚ) else (10658873/8857523403:ℚ))) (rate := (105263157/9999999914:ℚ))
    (children := {s264,s265}) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n264
    · exact n265

abbrev s267 : State := (103,1,268435456,{37,61,67,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n267 : Good 43 s267 := by
  refine Good.node (z := 104) (H := 2117) (e := 7)
    (cost := (fun f => if f=61 then (36939313/8976253039:ℚ) else if f=103 then (3667184/1507212621:ℚ) else (7184515/7601216863:ℚ))) (rate := (88596851/8416700842:ℚ))
    (children := ∅) (ds := [3,5,7,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s268 : State := (67,1,33554432,{13,37,61,67})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n268 : Good 44 s268 := by
  refine Good.node (z := 104) (H := 1740) (e := 7)
    (cost := (fun f => if f=13 then (11596146/9636397273:ℚ) else if f=61 then (10178733/2473432118:ℚ) else (7343320/6385016677:ℚ))) (rate := (61591580/5851200097:ℚ))
    (children := {s266,s267}) (ds := [3,5,7,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n266
    · exact n267

abbrev s269 : State := (103,0,268435456,{61,73,101,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n269 : Good 42 s269 := by
  refine Good.node (z := 104) (H := 2338) (e := 7)
    (cost := (fun f => if f=61 then (38616275/9383754811:ℚ) else if f=103 then (16732457/6877039810:ℚ) else (6366259/7438973624:ℚ))) (rate := (6366259/7438973624:ℚ))
    (children := ∅) (ds := [3,5,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s270 : State := (101,0,33554432,{13,61,73,101})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n270 : Good 43 s270 := by
  refine Good.node (z := 104) (H := 1839) (e := 7)
    (cost := (fun f => if f=13 then (11926300/9910755271:ℚ) else if f=61 then (22435691/5451872905:ℚ) else (9768569/8977314873:ℚ))) (rate := (9768569/8977314873:ℚ))
    (children := {s269}) (ds := [3,5,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n269

abbrev s271 : State := (127,1,17179869184,{17,61,73,103,127})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n271 : Good 42 s271 := by
  refine Good.node (z := 128) (H := 2766) (e := 13)
    (cost := (fun f => if f=17 then (60014239/8101922262:ℚ) else if f=61 then (9648376/2344555365:ℚ) else if f=103 then (11445767/4704210221:ℚ) else (5748650/7947508561:ℚ))) (rate := (1/95:ℚ))
    (children := ∅) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s272 : State := (103,1,134217728,{17,61,73,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n272 : Good 43 s272 := by
  refine Good.node (z := 128) (H := 2060) (e := 13)
    (cost := (fun f => if f=61 then (32310803/7851525117:ℚ) else if f=73 then (6050152/6228631423:ℚ) else if f=103 then (17912000/7361831971:ℚ) else (47763744/6448105439:ℚ))) (rate := (1/95:ℚ))
    (children := {s271}) (ds := [3,5,7,11,23]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n271

abbrev s273 : State := (73,1,16777216,{13,17,61,73})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n273 : Good 44 s273 := by
  refine Good.node (z := 104) (H := 1702) (e := 7)
    (cost := (fun f => if f=17 then (64443237/8699836991:ℚ) else if f=61 then (39091331/9499193416:ℚ) else if f=73 then (8230480/7000023217:ℚ) else (9312375/7738583596:ℚ))) (rate := (69277693/6581380834:ℚ))
    (children := {s270,s272}) (ds := [3,5,7,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n270
    · exact n272

abbrev s274 : State := (101,0,16777216,{13,37,61,101})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n274 : Good 44 s274 := by
  refine Good.node (z := 102) (H := 1418) (e := 7)
    (cost := (fun f => if f=13 then (158489139/8082946084:ℚ) else if f=61 then (41125071/9993392248:ℚ) else (7175666/5083959347:ℚ))) (rate := (7175666/5083959347:ℚ))
    (children := ∅) (ds := [3,5,7,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s275 : State := (61,1,8388608,{13,17,37,61})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n275 : Good 45 s275 := by
  refine Good.node (z := 102) (H := 1371) (e := 7)
    (cost := (fun f => if f=17 then (17297973/2335226353:ℚ) else if f=37 then (10330756/7076567835:ℚ) else if f=61 then (39378101/9568878519:ℚ) else (1/51:ℚ))) (rate := (50361322/4784325587:ℚ))
    (children := {s268,s273,s274}) (ds := [3,5,7,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n268
    · exact n273
    · exact n274

abbrev s276 : State := (103,1,268435456,{31,67,73,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n276 : Good 43 s276 := by
  refine Good.node (z := 104) (H := 1997) (e := 7)
    (cost := (fun f => if f=31 then (14684213/7268685401:ℚ) else if f=103 then (19638217/8071307165:ℚ) else (2815558/2809926881:ℚ))) (rate := (105263157/9999999914:ℚ))
    (children := ∅) (ds := [3,5,7,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s277 : State := (73,1,33554432,{13,31,67,73})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n277 : Good 44 s277 := by
  refine Good.node (z := 104) (H := 1659) (e := 7)
    (cost := (fun f => if f=31 then (10057643/4978533272:ℚ) else (10884318/9023099581:ℚ))) (rate := (91779520/8719054391:ℚ))
    (children := {s276}) (ds := [3,5,7,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n276

abbrev s278 : State := (67,1,16777216,{13,31,37,67})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n278 : Good 45 s278 := by
  refine Good.node (z := 74) (H := 1343) (e := 7)
    (cost := (fun f => if f=13 then (187339169/9554297614:ℚ) else if f=31 then (16669127/8251217863:ℚ) else (14707957/9869039087:ℚ))) (rate := (18982073/1803296934:ℚ))
    (children := {s277}) (ds := [3,5,7,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n277

abbrev s279 : State := (73,1,8388608,{13,17,31,73})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n279 : Good 45 s279 := by
  refine Good.node (z := 74) (H := 1321) (e := 7)
    (cost := (fun f => if f=17 then (12284812/1296730155:ℚ) else if f=31 then (19012987/9411428534:ℚ) else if f=73 then (8974731/5923322456:ℚ) else (129354274/6597067973:ℚ))) (rate := (88316013/8390021230:ℚ))
    (children := ∅) (ds := [3,5,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s280 : State := (37,1,4194304,{13,17,31,37})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n280 : Good 46 s280 := by
  refine Good.node (z := 74) (H := 1115) (e := 7)
    (cost := (fun f => if f=17 then (43788743/4622145089:ℚ) else if f=31 then (18753173/9282820607:ℚ) else if f=37 then (13804809/7689278570:ℚ) else (180579197/9209539040:ℚ))) (rate := (82228072/7811666837:ℚ))
    (children := {s262,s275,s278,s279}) (ds := [3,5,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact n262
    · exact n275
    · exact n278
    · exact n279

abbrev s281 : State := (103,0,2147483648,{19,47,61,67,103})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n281 : Good 43 s281 := by
  refine Good.node (z := 104) (H := 1880) (e := 7)
    (cost := (fun f => if f=47 then (19531451/7324294108:ℚ) else if f=61 then (14677626/3566663117:ℚ) else if f=67 then (2725467/2560576240:ℚ) else if f=103 then (24090471/9901183561:ℚ) else (41129189/3084689173:ℚ))) (rate := (2725467/2560576240:ℚ))
    (children := ∅) (ds := [3,5,7,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s282 : State := (67,0,268435456,{13,19,47,61,67})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n282 : Good 44 s282 := by
  refine Good.node (z := 104) (H := 1578) (e := 7)
    (cost := (fun f => if f=19 then (128096761/9607257071:ℚ) else if f=47 then (26429621/9911107861:ℚ) else if f=61 then (38297861/9306380208:ℚ) else (8236977/6494856358:ℚ))) (rate := (8236977/6494856358:ℚ))
    (children := {s281}) (ds := [3,5,7,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n281

abbrev s283 : State := (61,0,67108864,{13,17,19,47,61})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n283 : Good 45 s283 := by
  refine Good.node (z := 68) (H := 1270) (e := 7)
    (cost := (fun f => if f=17 then (44835493/6052791546:ℚ) else if f=19 then (17923426/1344256949:ℚ) else if f=47 then (13755062/5158148227:ℚ) else if f=61 then (27669104/6723592265:ℚ) else (52715959/2688513907:ℚ))) (rate := (7942396/5039450259:ℚ))
    (children := {s282}) (ds := [3,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n282

abbrev s284 : State := (67,0,134217728,{13,19,31,47,67})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n284 : Good 45 s284 := by
  refine Good.node (z := 68) (H := 1246) (e := 7)
    (cost := (fun f => if f=19 then (91910846/6893313447:ℚ) else if f=31 then (19268806/9538058949:ℚ) else if f=47 then (8268958/3100859233:ℚ) else if f=67 then (7797535/4853965536:ℚ) else (168077935/8571974683:ℚ))) (rate := (7797535/4853965536:ℚ))
    (children := ∅) (ds := [3,5,7,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s285 : State := (47,0,33554432,{13,17,19,31,47})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n285 : Good 46 s285 := by
  refine Good.node (z := 68) (H := 1048) (e := 7)
    (cost := (fun f => if f=17 then (74074074/9999999989:ℚ) else if f=19 then (105247049/7893528672:ℚ) else if f=31 then (10306417/5101676410:ℚ) else if f=47 then (24112350/9042131233:ℚ) else (122527203/6248887351:ℚ))) (rate := (2349409/1229915600:ℚ))
    (children := {s283,s284}) (ds := [3,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n283
    · exact n284

abbrev s286 : State := (67,1,16777216,{13,19,61,67})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n286 : Good 45 s286 := by
  refine Good.node (z := 68) (H := 1174) (e := 7)
    (cost := (fun f => if f=19 then (46995127/3524634523:ℚ) else if f=61 then (24225191/5886721392:ℚ) else if f=67 then (10742006/6300186481:ℚ) else (172776202/8811586297:ℚ))) (rate := (28626574/2719524527:ℚ))
    (children := ∅) (ds := [3,5,7,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s287 : State := (61,1,4194304,{13,17,19,61})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n287 : Good 46 s287 := by
  refine Good.node (z := 68) (H := 997) (e := 7)
    (cost := (fun f => if f=17 then (73967468/7807677171:ℚ) else if f=19 then (105247390/7893554239:ℚ) else if f=61 then (35327900/8584679681:ℚ) else (102964681/5251198726:ℚ))) (rate := (84880701/8063666588:ℚ))
    (children := {s286}) (ds := [3,5,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n286

abbrev s288 : State := (31,1,2097152,{13,17,19,31})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n288 : Good 47 s288 := by
  refine Good.node (z := 62) (H := 858) (e := 7)
    (cost := (fun f => if f=17 then (83380949/2751571316:ℚ) else if f=19 then (26063139/1954735423:ℚ) else if f=31 then (22555934/9665217647:ℚ) else (119443307/6091608653:ℚ))) (rate := (51061759/4850867103:ℚ))
    (children := {s280,s285,s287}) (ds := [3,5,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n280
    · exact n285
    · exact n287

abbrev s289 : State := (67,0,8388608,{13,37,47,67})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n289 : Good 45 s289 := by
  refine Good.node (z := 68) (H := 1040) (e := 7)
    (cost := (fun f => if f=37 then (257034706/9253249413:ℚ) else if f=47 then (20651864/7744448985:ℚ) else if f=67 then (18630651/9678623150:ℚ) else (181436263/9253249410:ℚ))) (rate := (18630651/9678623150:ℚ))
    (children := ∅) (ds := [3,5,7,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s290 : State := (47,0,2097152,{13,17,37,47})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n290 : Good 46 s290 := by
  refine Good.node (z := 68) (H := 884) (e := 7)
    (cost := (fun f => if f=17 then (43632667/5890410036:ℚ) else if f=37 then (138934133/5001628787:ℚ) else if f=47 then (17128901/6423337853:ℚ) else (74505910/3799801409:ℚ))) (rate := (981378/433278385:ℚ))
    (children := {s289}) (ds := [3,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n289

abbrev s291 : State := (37,1,131072,{13,17,37})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n291 : Good 47 s291 := by
  refine Good.node (z := 48) (H := 731) (e := 7)
    (cost := (fun f => if f=17 then (1/33:ℚ) else if f=37 then (96170554/3462139941:ℚ) else (1/51:ℚ))) (rate := (52350583/4973305376:ℚ))
    (children := {s290}) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n290

abbrev s292 : State := (19,1,65536,{13,17,19})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n292 : Good 48 s292 := by
  refine Good.node (z := 38) (H := 602) (e := 7)
    (cost := (fun f => if f=17 then (293045555/9670503308:ℚ) else if f=19 then (55260019/4144501422:ℚ) else (14273410/727943909:ℚ))) (rate := (190108153/4372487518:ℚ))
    (children := {s288,s291}) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n288
    · exact n291

abbrev s293 : State := (29,0,32768,{13,17,29})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n293 : Good 48 s293 := by
  refine Good.node (z := 30) (H := 474) (e := 5)
    (cost := (fun f => if f=17 then (222228509/7333540795:ℚ) else if f=29 then (33250611/7680891104:ℚ) else (175773409/8964443851:ℚ))) (rate := (40855651/9662361393:ℚ))
    (children := ∅) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s294 : State := (61,0,16777216,{5,13,17,47,61})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n294 : Good 46 s294 := by
  refine Good.node (z := 62) (H := 767) (e := 7)
    (cost := (fun f => if f=13 then (180428653/9201861297:ℚ) else if f=17 then (185678963/6127405774:ℚ) else if f=47 then (6418071/2406776611:ℚ) else if f=61 then (34610869/8410441156:ℚ) else (142769306/5568002929:ℚ))) (rate := (23676995/9068289004:ℚ))
    (children := ∅) (ds := [3,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s295 : State := (47,0,8388608,{5,13,17,31,47})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n295 : Good 47 s295 := by
  refine Good.node (z := 62) (H := 684) (e := 7)
    (cost := (fun f => if f=5 then (238286131/9293159105:ℚ) else if f=13 then (117731499/6004306442:ℚ) else if f=17 then (303030303/9999999998:ℚ) else (7944081/2712903643:ℚ))) (rate := (7944081/2712903643:ℚ))
    (children := {s294}) (ds := [3,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n294

abbrev s296 : State := (31,1,524288,{5,13,17,31})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n296 : Good 48 s296 := by
  refine Good.node (z := 48) (H := 602) (e := 7)
    (cost := (fun f => if f=13 then (62056433/3164878079:ℚ) else if f=17 then (31891743/1052427518:ℚ) else if f=31 then (155992265/4679767948:ℚ) else (59997025/2339883974:ℚ))) (rate := (77610519/7372999289:ℚ))
    (children := {s295}) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n295

abbrev s297 : State := (17,1,16384,{5,13,17})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n297 : Good 49 s297 := by
  refine Good.node (z := 32) (H := 454) (e := 7)
    (cost := (fun f => if f=13 then (38730976/1975279775:ℚ) else if f=17 then (233089675/7691959273:ℚ) else (29283085/1142040314:ℚ))) (rate := (381283844/8769528409:ℚ))
    (children := {s292,s293,s296}) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n292
    · exact n293
    · exact n296

abbrev s298 : State := (71,0,536870912,{13,37,47,61,71})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n298 : Good 44 s298 := by
  refine Good.node (z := 72) (H := 1046) (e := 7)
    (cost := (fun f => if f=37 then (42695695/1537045019:ℚ) else if f=47 then (16238501/6089437841:ℚ) else if f=61 then (23219729/5642394125:ℚ) else if f=71 then (53299427/7515219189:ℚ) else (47827189/2439186638:ℚ))) (rate := (17761483/9280374778:ℚ))
    (children := ∅) (ds := [3,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s299 : State := (61,2,67108864,{13,37,47,61})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n299 : Good 45 s299 := by
  refine Good.node (z := 72) (H := 1012) (e := 7)
    (cost := (fun f => if f=37 then (235851670/8490660113:ℚ) else if f=47 then (9129154/3423432733:ℚ) else if f=61 then (23070788/5606201455:ℚ) else (196078431/9999999980:ℚ))) (rate := (101275683/9621189866:ℚ))
    (children := {s298}) (ds := [3,5,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n298

abbrev s300 : State := (47,2,33554432,{13,31,37,47})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n300 : Good 46 s300 := by
  refine Good.node (z := 62) (H := 883) (e := 7)
    (cost := (fun f => if f=31 then (5429381/2394357016:ℚ) else if f=37 then (83782591/3016173274:ℚ) else if f=47 then (16231618/6086856745:ℚ) else (195944075/9993147816:ℚ))) (rate := (21175379/1482276528:ℚ))
    (children := {s299}) (ds := [3,5,11,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n299

abbrev s301 : State := (53,0,4194304,{13,31,37,53})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n301 : Good 46 s301 := by
  refine Good.node (z := 54) (H := 693) (e := 7)
    (cost := (fun f => if f=31 then (296734234/8902027015:ℚ) else if f=37 then (153693131/5532952712:ℚ) else if f=53 then (49353912/5182160755:ℚ) else (182899792/9327889383:ℚ))) (rate := (22200266/7681291997:ℚ))
    (children := ∅) (ds := [3]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s302 : State := (61,3,4194304,{13,37,61})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n302 : Good 46 s302 := by
  refine Good.node (z := 62) (H := 851) (e := 7)
    (cost := (fun f => if f=37 then (254694241/9168992674:ℚ) else if f=61 then (18866240/4584496319:ℚ) else (184331764/9400919955:ℚ))) (rate := (16322486/1142574019:ℚ))
    (children := ∅) (ds := [3,5,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s303 : State := (37,3,2097152,{13,31,37})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n303 : Good 47 s303 := by
  refine Good.node (z := 62) (H := 759) (e := 7)
    (cost := (fun f => if f=31 then (13592631/5151607111:ℚ) else if f=37 then (169790493/6112457747:ℚ) else (110589176/5640047973:ℚ))) (rate := (100945703/7066199198:ℚ))
    (children := {s300,s301,s302}) (ds := [3,5,13]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n300
    · exact n301
    · exact n302

abbrev s304 : State := (47,2,16777216,{13,19,31,47})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n304 : Good 47 s304 := by
  refine Good.node (z := 48) (H := 732) (e := 7)
    (cost := (fun f => if f=19 then (85380079/6403505922:ℚ) else if f=31 then (317172407/9515172201:ℚ) else if f=47 then (23979155/8764381059:ℚ) else (178404725/9098640969:ℚ))) (rate := (46176513/3232355909:ℚ))
    (children := ∅) (ds := [3,5,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s305 : State := (31,3,1048576,{13,19,31})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n305 : Good 48 s305 := by
  refine Good.node (z := 48) (H := 647) (e := 7)
    (cost := (fun f => if f=19 then (61760031/4632002320:ℚ) else if f=31 then (309061016/9271830475:ℚ) else (181611776/9262200563:ℚ))) (rate := (124765427/8733579879:ℚ))
    (children := {s303,s304}) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact n303
    · exact n304

abbrev s306 : State := (47,2,1048576,{13,37,47})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n306 : Good 47 s306 := by
  refine Good.node (z := 48) (H := 639) (e := 7)
    (cost := (fun f => if f=37 then (232670821/8376149553:ℚ) else if f=47 then (25012443/7978969273:ℚ) else (128804483/6569028630:ℚ))) (rate := (39611067/2772774685:ℚ))
    (children := ∅) (ds := [3,5,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s307 : State := (37,3,65536,{13,37})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n307 : Good 48 s307 := by
  refine Good.node (z := 48) (H := 567) (e := 7)
    (cost := (fun f => if f=37 then (180836771/6510123750:ℚ) else (184670719/9418206653:ℚ))) (rate := (136789954/9575296757:ℚ))
    (children := {s306}) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n306

abbrev s308 : State := (47,2,524288,{13,19,47})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n308 : Good 48 s308 := by
  refine Good.node (z := 48) (H := 550) (e := 7)
    (cost := (fun f => if f=19 then (63120043/4734003222:ℚ) else if f=47 then (24734905/6789731379:ℚ) else (113688744/5798125939:ℚ))) (rate := (39720367/2780425684:ℚ))
    (children := ∅) (ds := [3,5,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s309 : State := (19,3,32768,{13,19})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n309 : Good 49 s309 := by
  refine Good.node (z := 48) (H := 497) (e := 7)
    (cost := (fun f => if f=19 then (96453717/7234028767:ℚ) else (124245292/6336509889:ℚ))) (rate := (142096994/9946789569:ℚ))
    (children := {s305,s307,s308}) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact n305
    · exact n307
    · exact n308

abbrev s310 : State := (31,2,524288,{13,29,31})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n310 : Good 48 s310 := by
  refine Good.node (z := 32) (H := 532) (e := 7)
    (cost := (fun f => if f=29 then (24205092/5591376235:ℚ) else if f=31 then (255705753/7671172583:ℚ) else (48360587/2466389933:ℚ))) (rate := (363978383/8371502804:ℚ))
    (children := ∅) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s311 : State := (29,2,16384,{13,29})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n311 : Good 49 s311 := by
  refine Good.node (z := 32) (H := 410) (e := 7)
    (cost := (fun f => if f=29 then (47925055/9800673737:ℚ) else (186521234/9512582913:ℚ))) (rate := (371904350/8553800049:ℚ))
    (children := {s310}) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n310

abbrev s312 : State := (47,2,4194304,{5,13,31,47})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n312 : Good 48 s312 := by
  refine Good.node (z := 48) (H := 557) (e := 7)
    (cost := (fun f => if f=13 then (196078431/9999999980:ℚ) else if f=31 then (298910471/8967314126:ℚ) else if f=47 then (26545354/7379608405:ℚ) else (135157663/5271148852:ℚ))) (rate := (11129788/779085159:ℚ))
    (children := ∅) (ds := [3,5,11]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · simp

abbrev s313 : State := (31,3,262144,{5,13,31})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n313 : Good 49 s313 := by
  refine Good.node (z := 48) (H := 508) (e := 7)
    (cost := (fun f => if f=13 then (149082855/7603225588:ℚ) else if f=31 then (284807781/8544233425:ℚ) else (177385509/6918034846:ℚ))) (rate := (112786686/7895068019:ℚ))
    (children := {s312}) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl
    exact n312

abbrev s314 : State := (13,3,8192,{5,13})

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem n314 : Good 50 s314 := by
  refine Good.node (z := 32) (H := 406) (e := 7)
    (cost := (fun f => if f=13 then (165480139/8439487082:ℚ) else (114070546/4448751291:ℚ))) (rate := (238779365/5491925393:ℚ))
    (children := {s297,s309,s311,s313}) (ds := [3,5]) ?_ ?_
  · dsimp only [evidence]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact n297
    · exact n309
    · exact n311
    · exact n313

theorem home : Good 50 (13,3,8192,{5,13}) := n314

end H2Certificate

open H2Certificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1.H2 := by
  refine ⟨fun n b c D X => Good n (b,c,D,X), home, ?_, ?_⟩
  · intro b c D X h
    cases h
  · intro l b c D X h
    cases h with
    | full done => exact Or.inl done
    | node ok each =>
      obtain ⟨he,hH,aff,base,costs,mers,seed,priced,cut,kids⟩ := ok
      refine Or.inr ⟨_,_,_,_,_,he,hH,aff,base,costs,?_,?_,?_,cut,?_⟩
      · intro k
        rcases mers k with low | np | forced
        · exact Or.inl low
        · exact Or.inr (Or.inl (fun hp => np (passes_of_prime hp _)))
        · exact Or.inr (Or.inr forced)
      · intro j U hu
        dsimp only
        intro hj lo hi congr hp
        exact seed U hu j hj lo hi congr (passes_of_prime hp _)
      · intro k j U hu
        dsimp only
        intro hk lo hi hp active
        obtain ⟨gu,gj⟩ := lower_guards hk hi
        exact (priced U hu gu j gj k hk lo hi active).resolve_right
          (fun np => np (passes_of_prime hp _))
      · intro k j U hu
        dsimp only
        intro hk lo hi hp fresh
        obtain ⟨gu,gj⟩ := lower_guards hk (Nat.le_of_lt hi)
        exact each _ ((kids U hu gu j gj k hk lo hi fresh).resolve_right
          (fun np => np (passes_of_prime hp _)))
