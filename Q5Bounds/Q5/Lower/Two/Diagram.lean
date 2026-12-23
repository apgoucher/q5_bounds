-- Adapted from hzy's two-superhuge/lean/Two/Diagram.lean in hzyhhzy/laver-table-results.
import Q5Bounds.Q5.Lower.Epsilon

/-!
The two-row agreement construction, derived from an ordinary A_m whose
first row has period at least 32. No separate evaluations in A_17 or A_18
are necessary. Its auxiliary height k is the action 13(2), and the only
identity about 2^k-1 is proved uniformly from the exact hit lemma.
-/
set_option maxHeartbeats 3200000
namespace Q5Bounds.Q5.Lower.Two
open FiniteTable
variable {F : BinaryFamily} {m : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

private theorem residue {a i : Nat} (hi : i < m) (ha : f a 0 = i) :
    congruent m (i+1) a (2^i-1) := by
  change σ (a ⋆ 1) = i at ha
  rw [(F m).mul_one] at ha
  have hh := residue_at_signature hi ha
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi)] at hh
  unfold congruent
  rw [Nat.min_eq_left hi]
  apply mod_succ_injective (Nat.two_pow_pos _)
  rw [hh, Nat.sub_add_cancel (Nat.two_pow_pos i),
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_succ (by decide : 1 < 2))]

theorem boundary {i : Nat} (hi : i+1 ≤ m) (gen : f 1 0 = 1) :
    f (2^i-1) 1 = i+1 := by
  obtain ⟨sig,hit⟩ := LaverWA0.MoveExactCutoffAction.exactHit F (Nat.lt_succ_self i) hi
  have h : 2^(i+1)-2^i = 2^i := by rw [Nat.pow_succ]; omega
  rw [h] at sig hit
  have pr : (2^i-1) ⋆ 1 = 2^i := by
    rw [(F m).mul_one, Nat.sub_add_cancel (Nat.two_pow_pos i), Nat.mod_eq_of_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 2) hi)]
  have first : f (2^i-1) 0 = i := by
    change σ ((2^i-1) ⋆ 1) = i
    rwa [pr]
  have eq := act_application F m (2^i-1) 1 0
  rw [pr,first,gen,hit] at eq
  exact eq.symm

theorem low {a b i H : Nat} (hi : i+1 < m) (ha : f a 0 = i) (hb : f b 0 = i)
    (e : f (2^i-1) 1 = i+1) (top : f H (i+1) < m)
    {x : Nat} (hx : x < f H 1) : f (H ⋆ a) x = f (H ⋆ b) x := by
  have below := act_strict_below_cap F m (H ⋆ (2^i-1)) x _ hx (by rw [act_application,e]; exact top)
  rw [act_application,e] at below
  exact (congruent_read F m (congruent_transport F m
    (congruent_symm (residue (by omega) ha)) H) below).symm.trans
      (congruent_read F m (congruent_transport F m
        (congruent_symm (residue (by omega) hb)) H) below)

theorem splitInterpolation {A B a b c d ν : Nat}
    (a0 : f A 0 = 0) (a1 : f A 1 = a) (a2 : f A 2 = b)
    (sm : b < m) (ab : a < b) (ac : f A ν < c) (bs : σ B = b) (bc : f B b = c)
    (bd : f B c = d) (dm : d < m) (j1 : f 1 1 = 2) :
    let H := B ⊚ A
    f H 0 = 0 ∧ f H 1 = a ∧ f H 2 = c ∧ f H ν < d ∧
    ∀ x, x < a → f (H ⋆ 1) x < b := by
  intro H
  have g := act_strict_below_cap F m B _ _ ac (by omega)
  have j : f (A ⋆ 1) a = b := by rw [←a1,act_application,j1,a2]
  unfold H
  simp only [act_composition,a0,a1,a2,bc,(F m).comp_mul]
  refine ⟨fixes_below_signature F m B _ (by omega),fixes_below_signature F m B _ (by omega),
    trivial,by omega,?_⟩
  intro x hx
  have u := act_strict_below_cap F m (A ⋆ 1) _ _ hx (by omega)
  have eq := act_application F m B (A ⋆ 1) x
  rw [fixes_below_signature F m B x (by omega),
    fixes_below_signature F m B _ (by omega : f (A ⋆ 1) x < σ B)] at eq
  omega

structure Data (K T μ ν X k : Nat) : Prop where
  m17 : 9 ≤ m
  large : 5 < k
  μ17 : k+1 ≤ μ
  mν : ν < m
  μν : μ < ν
  j0 : f 1 0 = 1
  j1 : f 1 1 = 2
  k1 : f K 1 = 4
  ts : σ T = 1
  t1 : f T 1 = 4
  t4 : f T 4 = k
  t16 : f T k = μ
  e4 : f (2^4-1) 1 = 5
  e16 : f (2^k-1) 1 = k+1
  xx : f X μ = ν
  sq : congruent m ν X (K ⊚ K)

variable {K T μ ν X k : Nat}

theorem predecessor (h : Data (F:=F) (m:=m) K T μ ν X k) :
    let L := (T ⋆ T) - 1
    f L 0 = 4 ∧ f L 1 = k ∧ f L 2 = μ := by
  intro L
  have ss : σ (T ⋆ T) = 4 := by rw [signature_mul,h.ts,h.t1]
  have ne : T ⋆ T ≠ 0 := by
    intro e
    rw [e,signature_zero] at ss
    have := h.m17
    omega
  have l : L ⋆ 1 = T ⋆ T := by
    rw [(F m).mul_one,show L+1=T ⋆ T by unfold L;omega,Nat.mod_eq_of_lt ((F m).mul_lt ..)]
  have z : f L 0 = 4 := by change σ (L ⋆ 1) = 4;rw [l,ss]
  have u := act_application F m L 1 0
  rw [l,z,h.j0,←h.t1,act_application,h.t1,h.t4] at u
  have w := act_application F m L 1 1
  rw [h.j1,l,←u,←h.t4,act_application,h.t4,h.t16] at w
  exact ⟨z,u.symm,w.symm⟩

/-- The same two pairs of actors work simultaneously at every point of
    the initial interval. No bound involving K^4(0) is assumed. -/
theorem dual (h : Data (F:=F) (m:=m) K T μ ν X k) (H b : Nat)
    (zero : f H 0 = 0) (room : f H ν < m) (gap : b < f H 2)
    (compress : ∀ x, x < f H 1 → f (H ⋆ 1) x < b) :
    let P := H ⋆ 1
    let Y := H ⋆ K
    let U := H ⋆ T
    let G := Y ⋆ (Y ⋆ U)
    let L := (T ⋆ T) - 1
    let Z := (H ⋆ X) ⊚ (H ⋆ L)
    let r := f Y (f Y (f H 1))
    σ G = r ∧ f G r = f Z 0 ∧ f Y r = f Z 0 ∧ f Z (f H 2) = f H ν ∧
    ∀ x, x < f H 1 →
      f (G ⋆ Y) (f Z x) = f G (f Z x) ∧
      f (G ⋆ G) (f Z x) = f G (f Z x) ∧
      f G (f Z x) = f Z (f P x) ∧ f G (f Z x) < f Z b ∧
      (∃ a, f G a = f Z x ∧ f Y a = f Z x) := by
  intro P Y U G L Z r
  let M := H ⋆ L
  have l0 : f L 0 = 4 := (predecessor h).1
  have l1 : f L 1 = k := (predecessor h).2.1
  have l2 : f L 2 = μ := (predecessor h).2.2
  have m17 := h.m17
  have large := h.large
  have mμ := h.μ17
  have mν := h.μν
  have cap (i : Nat) (hi : i ≤ ν) := Nat.lt_of_le_of_lt (act_mono F m H hi) room
  have pos := act_strict_below_cap F m H 1 2 (by decide) (cap 2 (by omega))
  have z2 : f Z (f H 2) = f H ν := by
    unfold Z
    rw [act_composition,act_application,l2,act_application,h.xx]
  have live : f Z (f H 2) < m := by omega
  have zz (x : Nat) (hx : x < f H 2) : f Z x = f Y (f Y (f M x)) := by
    have hlt := act_strict_below_cap F m Z x _ hx live
    rw [z2] at hlt
    have same := congruent_transport F m h.sq H
    rw [(F m).mul_comp] at same
    unfold Z at hlt ⊢
    rw [act_composition] at hlt ⊢
    rw [congruent_read F m same hlt,act_composition]
  have gr (x : Nat) : f G (f Y (f Y x)) = f Y (f Y (f U x)) := by
    unfold G
    rw [act_application,act_application]
  have m0 : f M 0 = f H 4 := by
    have a := act_application F m H L 0
    rw [zero,l0] at a
    exact a
  have z0 := zz 0 (by omega)
  rw [m0] at z0
  have yt : f Y (f H 1) = f H 4 := by unfold Y; rw [act_application,h.k1]
  have ut : f U (f H 1) = f H 4 := by unfold U; rw [act_application,h.t1]
  refine ⟨?_,?_,?_,z2,?_⟩
  · unfold G U r
    rw [signature_mul,signature_mul,signature_mul,h.ts]
  · unfold r
    rw [gr,ut,z0]
  · unfold r
    rw [yt,z0]
  intro x hx
  have a : f M x = f U (f P x) := by
    have j := low (a:=L) (b:=T ⊚ 1) (by omega) l0
      (by rw [act_composition,h.j0,h.t1]) h.e4 (cap 5 (by omega)) hx
    rw [(F m).mul_comp,act_composition] at j
    exact j
  have b' : f M x = f Y (f P x) := by
    have j := low (a:=L) (b:=K ⊚ 1) (by omega) l0
      (by rw [act_composition,h.j0,h.k1]) h.e4 (cap 5 (by omega)) hx
    rw [(F m).mul_comp,act_composition] at j
    exact j
  have below := h.mν
  have c : f U (f M x) = f M (f P x) := by
    have j := low (i:=k) (a:=T ⊚ L) (b:=L ⊚ 1) (by omega)
      (by rw [act_composition,l0,h.t4]) (by rw [act_composition,h.j0,l1])
      h.e16 (cap (k+1) (by omega)) hx
    rw [(F m).mul_comp,(F m).mul_comp,act_composition,act_composition] at j
    exact j
  let d := f Y (f Y (f P x))
  have gd : f G d = f Z x := by
    unfold d
    rw [gr,←a,zz x (by omega)]
  have yd : f Y d = f Z x := by
    unfold d
    rw [←b',zz x (by omega)]
  have lt : f P x < b := compress x hx
  have gz : f G (f Z x) = f Z (f P x) := by
    rw [zz x (by omega),gr,c,zz _ (by omega)]
  refine ⟨?_,?_,gz,?_,d,gd,yd⟩
  · have t := act_application F m G Y d
    rwa [gd,yd] at t
  · have t := act_application F m G G d
    rwa [gd] at t
  · rw [gz]
    exact act_strict_below_cap F m Z _ _ lt
      (Nat.lt_trans (act_strict_below_cap F m Z _ _ gap live) live)

/-- Every auxiliary input is obtained by projection to at most A_9,
or from the given period hypothesis. -/
theorem concrete (hm : PeriodAtLeast32 (F m)) :
    Data (F:=F) (m:=m) 11 14 (f 7 2) (f 9 3) ((9 ⋆ 3) ⋆ 1) (f 13 2) := by
  have l := liftRows hm
  have d := higherData F m hm
  have u := upperWindowData F m hm
  have h := l.large
  have k1 := act_from_low F m 13 1 496 4 h (LowProducts.v13_2 (F 9)) (by decide) (by decide)
  have νm : f 9 3 < m := u.nu_eight.trans (d.eight_lt_upper.trans d.upper_below)
  have μν : f 7 2 < f 9 3 := d.mu_lt_five.trans (d.five_lt_six.trans
    (d.six_lt_seven.trans u.c_nu))
  have h13 : 13 ⋆ 1 = 14 := by
    have big : 512 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [(F m).mul_one, Nat.mod_eq_of_lt (by omega)]
  have inc := act_strict_below_cap F m 13 2 4 (by decide)
    (by rw [l.a134]; exact μν.trans νm)
  rw [l.a134] at inc
  refine ⟨h,l.a132,inc,νm,μν,l.j0,l.j1,l.k1,signature_from_nine m 14 1 h (by decide) (by decide),
    ?_,?_,?_,l.a151,boundary (by omega) l.j0,u.Xmu,u.Xsquare⟩
  · simpa only [h13,l.a130,l.j0,k1] using act_application F m 13 1 0
  · simpa only [h13,k1,l.j1] using act_application F m 13 1 1
  · simpa only [h13,l.j2,l.a134] using act_application F m 13 1 2

theorem window (hm : PeriodAtLeast32 (F m)) (H : Nat) (hz : f H 0 = 0) (b : 9 ≤ f 7 2)
    (h : 9 ≤ m) (lo : f 7 2 < f 11 4) (hi : f 11 4 < f 11 (f 7 2))
    (live : f H (f 11 (f 7 2)) < m) :
    let Y := H ⋆ 11
    let v := f H 1
    let q := f H 2
    let w := f H 4
    let τ := f H (f 7 2)
    let r := f Y (f Y v)
    0 < v ∧ v < q ∧ q < w ∧ w < τ ∧ τ < r ∧ r < f Y τ ∧
    f Y 0 = q ∧ f Y v = w ∧ f Y q = τ ∧ f Y w = r ∧ σ Y = 0 := by
  intro Y v q w τ r
  have b9 : 9 ≤ m := by omega
  have d := higherData F m hm
  have inc (a c : Nat) (ac : a < c) (cap : c ≤ f 11 (f 7 2)) :=
    act_strict_below_cap F m H a c ac (Nat.lt_of_le_of_lt (act_mono F m H cap) live)
  have y0 : f Y 0 = q := by
    have t := act_application F m H 11 0
    rw [hz,d.k0] at t; exact t
  have t : f Y v = w := by unfold Y v;rw [act_application,d.k1]
  have t2 : f Y q = τ := by unfold Y q;rw [act_application,d.k2]
  have t3 : f Y w = r := by unfold r;rw [t]
  have eq : r = f H (f 11 4) := by rw [←t3];unfold Y w;rw [act_application]
  have yτ : f Y τ = f H (f 11 (f 7 2)) := act_application ..
  have p := inc 0 1 (by decide) (by omega)
  rw [hz] at p
  refine ⟨p,inc 1 2 (by decide) (by omega), inc 2 4 (by decide) (by omega),
    inc 4 (f 7 2) (by omega) (by omega),?_,?_,y0,t,t2,t3,?_⟩
  · rw [eq]; exact inc _ _ lo (by omega)
  · rw [eq,yτ]; exact inc _ _ hi (Nat.le_refl _)
  · unfold Y
    rw [signature_mul,signature_from_nine m 11 0 b9 (by decide) (by decide),hz]

def Four (F : BinaryFamily) (m n : Nat) (t : Nat → Nat) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → l ≤ n →
    ∃ a, signature m a = t i ∧ act F m a (t i) = t j ∧
      act F m a (t j) = t k ∧ act F m a (t k) = t l

def skip (s i : Nat) := if i < s then i else i+1

/-- Interface after GridSeed.prepend. The four-point hypothesis on t
    only needs its prefix through n+1. The second interpolation uses
    three further points. -/
theorem grid {u t : Nat → Nat} {s n R : Nat} (hm : PeriodAtLeast32 (F m)) (lo : 2 ≤ s) (hi : s < n)
    (h : Data (F:=F) (m:=m) 11 14 (f 7 2) ν X k) (μΘ : f 7 2 < f 11 4)
    (θL : f 11 4 < f 11 (f 7 2)) (llnu : f 11 (f 7 2) < ν)
    (r0 : f R 0 = 1) (r1 : f R 1 = 2) (r2 : ν < f R 2)
    (t0 : t 0 = 0) (tr : ∀ i, i ≤ n+3 → t (i+1) = f R (u i))
    (inc : ∀ i j, i < j → j ≤ n+4 → t i < t j)
    (cap : t (n+4) < m) (four : Four F m (n+1) t)
    (orbit : Four F m (n+3) u)
    (interp : ∃ I, f I 0 = u (s-1) ∧ f I 1 = u s ∧ f I 2 < u (s+1)) :
    ∃ (z : Nat → Nat) (v q w τ r Y G : Nat),
      (∀ i j, i < j → j ≤ n → z i < z j) ∧ z n < m ∧ Four F m n z ∧
      0 < v ∧ v < q ∧ q < w ∧ w < τ ∧ τ < r ∧ r < z 0 ∧
      σ Y = 0 ∧ f Y 0 = q ∧ f Y v = w ∧ f Y q = τ ∧ f Y w = r ∧
      σ G = r ∧ f G r = z 0 ∧ f Y r = z 0 ∧
      ∀ i, i < s → f (G ⋆ Y) (z i) = f G (z i) ∧
        f (G ⋆ G) (z i) = f G (z i) ∧ f G (z i) < z s := by
  obtain ⟨I,i0,i1,i2⟩ := interp
  obtain ⟨e,es,e1,e2,_⟩ := orbit s (n+1) (n+2) (n+3) (by omega)
    (by omega) (by omega) (by omega)
  have tm (i : Nat) (d : i ≤ n+4) : t i < m := by
    rcases Nat.eq_or_lt_of_le d with eq|lt
    · rwa [eq]
    · exact Nat.lt_trans (inc i _ lt (Nat.le_refl _)) cap
  let A := R ⋆ I
  let B := R ⋆ e
  have a0 : f A 0 = 0 := by
    apply fixes_below_signature
    unfold A
    rw [signature_mul]
    have q := act_mono F m R (Nat.zero_le (σ I))
    omega
  have a1 : f A 1 = t s := by
    have w := act_application F m R I 0
    rw [r0,i0,←tr (s-1) (by omega),Nat.sub_add_cancel (by omega : 1 ≤ s)] at w
    exact w
  have a2 : f A 2 = t (s+1) := by
    have w := act_application F m R I 1
    rw [r1,i1,←tr s (by omega)] at w
    exact w
  have ac : f A ν < t (n+2) := by
    have ucap := tm (s+2) (by omega)
    have l := inc (s+2) (n+2) (by omega) (by omega)
    rw [tr (s+1) (by omega)] at ucap l
    have sm := act_strict_below_cap F m R _ _ i2 ucap
    have sm' : f A (f R 2) = f R (f I 2) := act_application ..
    exact Nat.lt_trans (act_strict_below_cap F m A _ _ r2 (by omega)) (by omega)
  have bs : σ B = t (s+1) := by unfold B;rw [signature_mul,es,tr s (by omega)]
  have bc : f B (t (s+1)) = t (n+2) := by
    unfold B
    rw [tr s (by omega),tr (n+1) (by omega),act_application,e1]
  have bd : f B (t (n+2)) = t (n+3) := by
    unfold B
    rw [tr (n+1) (by omega),tr (n+2) (by omega),act_application,e2]
  let H := B ⊚ A
  have g := splitInterpolation a0 a1 a2 (tm _ (by omega))
    (inc _ _ (by omega) (by omega)) ac bs bc bd (tm _ (by omega)) h.j1
  obtain ⟨hz,h1,h2,hv,short⟩ := g
  have room : f H ν < m := Nat.lt_trans hv (tm _ (by omega))
  have htwo : f H 2 = t (n+2) := h2
  have hone : f H 1 = t s := h1
  let Y := H ⋆ 11
  let G := Y ⋆ (Y ⋆ (H ⋆ 14))
  let L := (14 ⋆ 14) - 1
  let Z := (H ⋆ X) ⊚ (H ⋆ L)
  let r := f Y (f Y (f H 1))
  let z (i : Nat) := f Z (t (skip s i))
  have below : t (s+1) < f H 2 := by rw [htwo];exact inc _ _ (by omega) (by omega)
  have core := dual h H (t (s+1)) hz room below (by rw [hone];exact short)
  obtain ⟨gs,gr,yr,endpt,common⟩ := core
  have top : f Z (f H 2) < m := by rw [show f Z (f H 2) = f H ν from endpt];exact room
  have lift (i : Nat) (l : i ≤ n+1) : f Z (t i) < m := by
    have v : t i < f H 2 := by rw [htwo];exact inc _ _ (by omega) (by omega)
    exact Nat.lt_trans (act_strict_below_cap F m Z _ _ v top) top
  have start : z 0 = f Z 0 := by unfold z skip;rw [if_pos (by omega : 0 < s),t0]
  have sel (i j : Nat) (lt : i < j) : skip s i < skip s j := by
    unfold skip;split <;> split <;> omega
  have last (i : Nat) (a : i ≤ n) : skip s i ≤ n+1 := by unfold skip;split <;> omega
  have zfour : Four F m n z := by
    intro i j k l ij jk kl ln
    obtain ⟨a,sa,x,y,w⟩ := four _ _ _ _ (sel _ _ ij) (sel _ _ jk) (sel _ _ kl) (last _ ln)
    unfold z
    exact ⟨Z ⋆ a,by rw [signature_mul,sa],by rw [act_application,x],
      by rw [act_application,y],by rw [act_application,w]⟩
  have small := Nat.lt_trans (act_strict_below_cap F m H _ _ llnu room) room
  obtain ⟨v0,vq,qw,wτ,τr,rL,y0,yv,yq,yw,ys⟩ := window hm H hz (liftRows hm).lower h.m17 μΘ θL small
  have ly : f Y (f H (f 7 2)) < f Y r := act_strict_below_cap F m Y _ _ τr
    (by rw [show f Y r = f Z 0 from yr,←start]; exact lift _ (last 0 (Nat.zero_le _)))
  refine ⟨z,_,_,_,_,r,Y,G,?_,lift _ (last _ (Nat.le_refl _)),zfour,v0,vq,qw,wτ,τr,
    ?_,ys,y0,yv,yq,yw,gs,?_,?_,?_⟩
  · intro i j ij jl
    exact act_strict_below_cap F m Z _ _ (inc _ _ (sel _ _ ij) (by have := last _ jl;omega))
      (lift _ (last _ jl))
  · rw [start,←show f Y r = f Z 0 from yr]
    exact Nat.lt_trans rL ly
  · rw [start];exact gr
  · rw [start];exact yr
  · intro i lowI
    obtain ⟨first,second,_,lt,_⟩ := common (t i)
      (by rw [hone]; exact inc _ _ lowI (by omega))
    unfold z skip
    rw [if_pos lowI,if_neg (Nat.lt_irrefl s)]
    exact ⟨first,second,lt⟩

def Diagram (F : BinaryFamily) (m n s : Nat) : Prop :=
  ∃ (z : Nat → Nat) (v q w τ r Y G : Nat), Grid F m n z ∧
      0 < v ∧ v < q ∧ q < w ∧ w < τ ∧ τ < r ∧ r < z 0 ∧
      signature m Y = 0 ∧ act F m Y 0 = q ∧ act F m Y v = w ∧ act F m Y q = τ ∧ act F m Y w = r ∧
      signature m G = r ∧ act F m G r = z 0 ∧ act F m Y r = z 0 ∧
      ∀ i, i < s → act F m ((F m).mul G Y) (z i) = act F m G (z i) ∧
        act F m ((F m).mul G G) (z i) = act F m G (z i) ∧ act F m G (z i) < z s

variable {n s : Nat}

theorem scale (hm : PeriodAtLeast32 (F m))
    {u : Nat → Nat} (g : GridSeed F m (n+4) u)
    (small : u (n+4) ≤ f 9 3) (lo : 2 ≤ s) (hi : s < n) : Diagram F m n s := by
  obtain ⟨R,r0,r1,r2,rv⟩ := scaleActor hm
  have l := liftRows hm
  have d := higherData F m hm
  have h := upperWindowData F m hm
  have tail : f 11 (f 7 2) < f 9 3 := by rw [d.k_mu]; exact d.six_lt_seven.trans h.c_nu
  have before : f 11 4 < f 11 (f 7 2) := by rw [d.k_mu]; exact d.five_lt_six
  have big : 4 < f R 2 :=
    (Nat.lt_of_lt_of_le (by decide : 4 < 9) l.lower).trans
      (l.mu_lt.trans (before.trans (tail.trans r2)))
  have live := Nat.lt_of_le_of_lt (act_mono F m R small) rv
  have t := g.prepend (by omega) R r0 r1 big live l.j0 l.j1 l.j2
  have inp := g.interp (j := s-1) (k := s) (by omega) (by omega)
  let a := fun i => if i = 0 then 0 else f R (u (i-1))
  have move : ∀ i, i ≤ n+3 → a (i+1) = f R (u i) := by intro i _; simp [a]
  have L : Four F m (n+1) a :=
    fun _ _ _ _ i j k h => t.four i j k (by omega)
  have U : Four F m (n+3) u :=
    fun _ _ _ _ i j k h => g.four i j k (by omega)
  obtain ⟨z,v,q,w,τ,r,Y,G,inc,cap,orbit,rest⟩ := grid hm lo hi (concrete hm)
    l.mu_lt before tail r0 r1 r2 (show a 0 = 0 from rfl) move
    (fun _ _ i j => t.strict i j) t.cap L U inp
  exact ⟨z,v,q,w,τ,r,Y,G,⟨fun {i j} => inc i j, cap, fun {i j k l} => orbit i j k l⟩, rest⟩

theorem funded (hm : PeriodAtLeast32 (F m)) (hn : n ≤ gridLimit)
    (lo : 2 ≤ s) (hi : s < n) : Diagram F m n s := by
  obtain ⟨_,g,hy⟩ := fundedSeed hm hn
  exact scale hm g hy.le lo hi

end Q5Bounds.Q5.Lower.Two
