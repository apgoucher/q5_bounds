import Q5Bounds.Q5.Lower.Two.Diagram

/-!
# A table supporting the compiler below the column-64 threshold

Adapted from hzy's LowCap, SmallLine, SmallScale, SmallProject, SmallRelay,
SmallSeed and SmallGrid in hzyhhzy/laver-table-results, two-superhuge/lean/Two.
We start in a table witnessing q(5), so the low-row identities already
follow from the period-32 calculation. The construction builds a line,
turns the line into a grid large enough for the fixed symbol budget, and
projects the resulting diagram to a smaller order independent of the input.
-/

namespace Q5Bounds.Q5
open FiniteTable

/-- The left-associated row ((13 * 14) * 12) * 7 used to define dₙ. -/
def thresholdRow {s : Nat} (T : FiniteTable s) : Nat :=
  T.mul (T.mul (T.mul 13 14) 12) 7

namespace Lower.Two.Small
open LowProducts

private theorem ten (F : BinaryFamily) (m : Nat) (hm : PeriodAtLeast32 (F m)) :
    congruent m (act F m 7 2) 10 ((F m).mul 8 2) := by
  have l := liftRows hm
  have h9 := l.large
  have nine : act F m 9 2 = act F m 7 2 := by
    have n1 := act_from_low F m 9 1 508 2 h9 (v9_2 (F 9)) (by decide) (by decide)
    simpa only [n1, l.j1, (ten_low F m hm).2.2] using (next_small F m 9 1 h9 (by decide)).symm
  have he := flatten_step F m (r := act F m 7 2) (a := 8) (word := 9) (tail := 1) (c := 1)
    (by rw [mul_next_small F m 8 h9 (by decide)]; rfl)
    (by rw [signature_from_nine m 8 3 h9 (by decide) (by decide), ← nine]
        exact act_mono F m 9 (by decide))
  simpa only [mul_next_small F m 9 h9 (by decide), mul_next_small F m 1 h9 (by decide)] using he

variable (F : BinaryFamily) (m : Nat)
theorem strictLeft (P x y : Nat) (h : x < y) (hx : act F m P x < m) :
    act F m P x < act F m P y := by
  by_cases hy : act F m P y < m
  · exact act_strict_below_cap F m P x y h hy
  · omega

/- The order-17 computation of 13[2] = 16 is only needed later,
when comparing this diagram with the first crossing for row 13. -/
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

def inner := (F m).mul ((F m).mul 13 14) 12
def bound := act F m (thresholdRow (F m)) 6

theorem entrance (hm : PeriodAtLeast32 (F m)) :
    σ (inner F m) = 2 ∧ f (inner F m) 2 = f 7 2 ∧
    f (inner F m) (f 7 2) = f 13 (f 13 2) ∧ f (inner F m ⋆ 7) (f 7 2) = f 13 (f 13 2) := by
  have d := liftRows hm
  have h9 := d.large
  have b1 := act_from_low F m 13 1 496 4 h9 (v13_2 (F 9)) (by decide) (by decide)
  have a2 := act_from_low F m 12 2 464 4 h9 (v12_4 (F 9)) (by decide) (by decide)
  have a4 : f 12 4 = f 7 2 := by
    simpa only [d.k1,d.j1,d.k2] using next_small F m 11 1 h9 (by decide)
  let X := 13 ⋆ 14
  let Q := inner F m
  have x4 : f X 4 = f 7 2 := (application_at F m 13 14 b1
    (act_from_low F m 14 1 240 4 h9 (v14_2 (F 9)) (by decide) (by decide))).trans d.a134
  have y : f 14 4 = f 13 2 := by
    have e := next_small F m 13 1 h9 (by decide)
    rw [b1, act_from_low F m 1 1 12 2 h9 (v1_2 (F 9)) (by decide) (by decide)] at e
    exact e
  have xa : f X (f 7 2) = f 13 (f 13 2) := application_at F m 13 14 d.a134 y
  have xs : σ X = 4 := by
    unfold X
    rw [signature_mul,signature_from_nine m 14 1 h9 (by decide) (by decide), b1]
  have x2 := fixes_below_signature F m X 2 (by omega)
  have q2 : f Q 2 = f 7 2 := (application_at F m X 12 x2 a2).trans x4
  have qa : f Q (f 7 2) = f 13 (f 13 2) := (application_at F m X 12 x4 a4).trans xa
  refine ⟨?_, q2, qa, ?_⟩
  · unfold inner
    rw [signature_mul,signature_from_nine m 12 2 h9 (by decide) (by decide)]
    exact x2
  · exact (application_at F m Q 7 q2 rfl).trans qa

structure Core (cut : Nat) where
  hm : PeriodAtLeast32 (F m)
  a : Nat
  δ : Nat
  b : Nat
  ξ : Nat
  ν : Nat
  g : Nat
  e : Nat
  K : Nat
  X : Nat
  a2 : a = f 7 2
  sg : σ g = 0
  R : Nat
  lo : 9 ≤ a
  ad : a < δ
  db : δ < b
  bx : b < ξ
  xn : ξ < ν
  nc : ν < cut
  cm : cut < m
  g0 : f g 0 = 1
  g1 : f g 1 = a
  ga : f g a = b
  es : σ e = δ
  eb : f e b = ξ
  eg2 : b < f e (f g 2)
  k0 : f K 0 = a
  k1 : f K 1 = b
  ka : f K a = ξ
  xx : f X ξ = ν
  sq : congruent m ν X (K ⊚ K)
  r0 : f R 0 = 1
  r1 : f R 1 = a
  r2 : ν < f R 2
  rn : f R ν < cut

set_option maxHeartbeats 8000000 in
theorem makeCore (hm : PeriodAtLeast32 (F m)) (cut : bound F m < m) :
    Nonempty (Core F m (bound F m)) := by
  have h9 := (liftRows hm).large
  have d := higherData F m hm
  let Q := inner F m
  let B := Q ⋆ 7
  let ξ := f B 2
  change f B 6 < m at cut
  have b46 := act_strict_below_cap F m B 4 6 (by decide) cut
  have b4m : f B 4 < m := by omega
  have x4 : ξ < f B 4 := act_strict_below_cap F m B 2 4 (by decide) b4m
  have hx : ξ < m := by omega
  let e := (F m).mul B 1
  let g := (F m).mul Q 1
  let h := (F m).mul Q 2
  let z := (F m).mul Q 3
  let L := (F m).mul g 1
  let T := e ⋆ h
  let K := T ⋆ g
  let a := act F m 7 2
  let δ := act F m Q 3
  let b := act F m Q 4
  let φ := act F m g 2
  let ψ := act F m h 2
  let c := act F m e ψ
  let u := act F m e φ
  have lo : 9 ≤ a := d.mu_lower
  obtain ⟨qs,q2,qa,ba⟩ := entrance F m hm
  have q0 := fixes_below_signature F m Q 0 (by rw [qs]; decide)
  have q1 := fixes_below_signature F m Q 1 (by rw [qs]; decide)
  have b0 : act F m B 0 = δ :=
    application_at F m Q 7 q0 (act_from_low F m 7 0 8 3 h9 ((F 9).mul_one 7) (by decide) (by decide))
  have b1 : act F m B 1 = b :=
    application_at F m Q 7 q1 (act_from_low F m 7 1 496 4 h9 (v7_2 (F 9)) (by decide) (by decide))
  have j0 := act_from_low F m 1 0 2 1 h9 (v1_1 (F 9)) (by decide) (by decide)
  have j1 := act_from_low F m 1 1 12 2 h9 (v1_2 (F 9)) (by decide) (by decide)
  have j2 := act_from_low F m 1 2 240 4 h9 (v1_4 (F 9)) (by decide) (by decide)
  have g0 : act F m g 0 = 1 := (application_at F m Q 1 q0 j0).trans q1
  have g1 : act F m g 1 = a := (application_at F m Q 1 q1 j1).trans q2
  have ga : act F m g a = b := application_at F m Q 1 q2 j2
  have h1 : act F m h 1 = a :=
    (application_at F m Q 2 q1 (act_from_low F m 2 1 12 2 h9 (v2_2 (F 9)) (by decide) (by decide))).trans q2
  have n1 := mul_next_small F m 1 h9 (by decide)
  have n2 := mul_next_small F m 2 h9 (by decide)
  have gg : (F m).mul g g = h := by dsimp [g,h]; rw [←(F m).mul_distrib,n1]
  have hg : (F m).mul h g = z := by dsimp [h,g,z]; rw [←(F m).mul_distrib,n2]
  have z1 : act F m z 1 = δ :=
    application_at F m Q 3 q1 (act_from_low F m 3 1 8 3 h9 (v3_2 (F 9)) (by decide) (by decide))
  have za : act F m z a = b :=
    application_at F m Q 3 q2 (act_from_low F m 3 2 464 4 h9 (v3_4 (F 9)) (by decide) (by decide))
  have L1 : act F m L 1 = a := (application_at F m g 1 g0 j0).trans g1
  have La : act F m L a = φ := application_at F m g 1 g1 j1
  have Lφ : act F m L φ = act F m g 4 := application_at F m g 1 rfl j2
  have eb : act F m e b = ξ := application_at F m B 1 b1 j1
  have ed : act F m e δ = b := (application_at F m B 1 b0 j0).trans b1
  have bm : b < ξ := by rw [←b1]; exact act_strict_below_cap F m B 1 2 (by decide) hx
  have φb : φ < b := by rw [←ga]; exact act_strict_below_cap F m g 2 a (by omega) (by rw [ga];omega)
  have φm : φ < m := by omega
  have ad : a < δ := by
    have am := Nat.lt_of_le_of_lt (act_mono F m g (by decide : 1 ≤ 2)) φm
    rw [g1] at am
    change act F m Q 2 = a at q2
    rw [←q2] at am ⊢
    exact strictLeft F m Q 2 3 (by decide) am
  have gj : congruent m 2 g 1 := by rw [←qs]; exact app_critical F m Q 1
  have hl : congruent m φ h L := by rw [←gg]; exact congruent_transport F m gj g
  have L2 : act F m L 2 = ψ := congruent_read F m (congruent_symm hl)
    (by rw [←La]; exact act_strict_below_cap F m L 2 a (by omega) (by rwa [La]))
  have ψφ : ψ < φ := by
    rw [←L2,←La]; exact act_strict_below_cap F m L 2 a (by omega) (by rwa [La])
  have zt : congruent m ψ z ((F m).mul L 1) := by
    rw [←hg]
    exact congruent_trans (congruent_lower (congruent_mul F m hl (congruent_refl m φ g)) (Nat.le_of_lt ψφ))
      (by rw [←L2]; exact congruent_transport F m gj L)
  have z2 : act F m z 2 < ψ := by
    have eq : act F m ((F m).mul L 1) a = ψ := (application_at F m L 1 L1 j1).trans L2
    have ht := act_strict_below_cap F m ((F m).mul L 1) 2 a (by omega) (by rw [eq];omega)
    rw [eq] at ht
    rw [←congruent_read F m (congruent_symm zt) ht]
    exact ht
  have dψ : δ < ψ := by
    have he := act_strict_below_cap F m z 1 2 (by decide) (by omega)
    omega
  have es : signature m e = δ := by
    dsimp [e]; rw [signature_mul,signature_from_nine m 1 0 h9 (by decide) (by decide),b0]
  have ea := fixes_below_signature F m e a (by rw [es];exact ad)
  have e1 := fixes_below_signature F m e 1 (by rw [es];omega)
  have um : u < m := by
    have hu' := act_strict_below_cap F m e φ b φb (by rw [eb];omega)
    unfold u; omega
  have bc : b < c := by
    rw [←ed]; exact act_strict_below_cap F m e δ ψ dψ
      (Nat.lt_of_le_of_lt (act_mono F m e (Nat.le_of_lt ψφ)) um)
  have cu : c < u := act_strict_below_cap F m e ψ φ ψφ um
  have db : δ < b := by
    rw [←z1,←za]; exact act_strict_below_cap F m z 1 a (by omega) (by rw [za];omega)
  have ux : u ≤ ξ := by rw [←eb]; exact Nat.le_of_lt (act_strict_below_cap F m e φ b φb (by rw [eb];omega))
  have xt : ξ ≤ f Q a := by
    rw [qa,←ba]; exact act_mono F m B (by omega : 2 ≤ a)
  have e8 : congruent m (ξ) e ((F m).mul Q 8) := by
    have he := congruent_transport F m gj B
    dsimp [B,g] at he
    rw [←(F m).mul_distrib, mul_next_small F m 7 h9 (by decide)] at he
    exact congruent_symm he
  have st : congruent m ξ T (Q ⋆ 10) := by
    have he := congruent_transport F m (ten F m hm) Q
    rw [(F m).mul_distrib] at he
    exact congruent_trans (congruent_mul F m e8 (congruent_refl _ _ h)) (congruent_symm (congruent_lower he xt))
  have k11 : congruent m ξ K ((F m).mul Q 11) := by
    have he := congruent_mul F m st (congruent_refl m ξ g)
    unfold g at he
    rw [←(F m).mul_distrib, mul_next_small F m 10 h9 (by decide)] at he
    exact he
  have ksq : congruent m ξ K ((F m).comp g g) := by
    have he := congruent_transport F m d.square Q
    rw [(F m).mul_comp] at he
    exact congruent_trans k11 (congruent_lower he xt)
  have k1 : act F m K 1 = b := by
    have he : act F m ((F m).comp g g) 1 = b := by rw [act_composition,g1,ga]
    exact (congruent_read F m (congruent_symm ksq) (Nat.lt_of_le_of_lt (Nat.le_of_eq he) (by omega))).symm.trans he
  have k0 : act F m K 0 = a := by
    have he : act F m ((F m).comp g g) 0 = a := by rw [act_composition,g0,g1]
    exact (congruent_read F m (congruent_symm ksq) (Nat.lt_of_le_of_lt (Nat.le_of_eq he) (by omega))).symm.trans he
  have ha : f h a = b := by
    rw [←gg,←g1,act_application,g1,ga]
  have ta : f T a = ξ := (application_at F m e h ea ha).trans eb
  have t1 : f T 1 = a := (application_at F m e h e1 h1).trans ea
  have t2 : f T 2 = c := application_at F m e h (fixes_below_signature F m e 2 (by omega)) rfl
  have ka : f K a = ξ := (application_at F m T g t1 g1).trans ta
  have k2 : f K 2 < ξ := by rw [←ka]; exact act_strict_below_cap F m K 2 a (by omega) (by rw [ka];omega)
  have φφ : f g φ = f K 2 := by
    have eq := congruent_read F m ksq k2
    rw [act_composition] at eq
    exact eq.symm
  have d8 : f g δ < ξ := by
    have hh := act_strict_below_cap F m g δ φ (by omega) (by rw [φφ];omega)
    omega
  let X := T ⋆ (T ⋆ 1)
  let ν := f T c
  have xx : f X ξ = ν :=
    (application_at F m T (T ⋆ 1) ta ((application_at F m T 1 t1 j1).trans t2))
  have hφ : f h φ = f K 2 := by rw [←gg]; exact (act_application F m g g 2).trans φφ
  have hψ := act_strict_below_cap F m h ψ φ ψφ (by rw [hφ];omega)
  have eξ : f e ξ = f B 4 := application_at F m B 1 rfl j2
  have n4 : ν < f B 4 := by
    change f (e ⋆ h) (f e ψ) < _
    rw [act_application,←eξ]
    exact act_strict_below_cap F m e _ _ (by omega) (by omega)
  have Xsq : congruent m ν X (K ⊚ K) := by
    have kk : congruent m c (T ⋆ 1) K := by rw [←t2]; exact congruent_transport F m (congruent_symm gj) T
    have k := congruent_transport F m (congruent_trans kk (congruent_lower ksq (by omega))) T
    rw [(F m).mul_comp] at k
    exact k
  have nav := act_strict_below_cap F m T a c (by omega) (by change ν < m;omega)
  have xn : ξ < ν := by rw [ta] at nav;exact nav

  have gs : σ g = 0 := by
    unfold g; rw [signature_mul,signature_from_nine m 1 0 h9 (by decide) (by decide),q0]
  let Y := B ⋆ 15
  let R := Y ⋆ g
  have sy : σ Y = δ := by
    unfold Y; rw [signature_mul,signature_from_nine m 15 0 h9 (by decide) (by decide),b0]
  have yd : f Y δ = f B 4 := application_at F m B 15 b0
    (act_from_low F m 15 0 16 4 h9 ((F 9).mul_one 15) (by decide) (by decide))
  have yx : f Y ξ = f B 6 := application_at F m B 15 rfl
    (act_from_low F m 15 2 64 6 h9 (v15_4 (F 9)) (by decide) (by decide))
  have yf (i : Nat) (l : i < δ) := fixes_below_signature F m Y i (by omega)
  have r0 : f R 0 = 1 := (application_at F m Y g (yf 0 (by omega)) g0).trans (yf 1 (by omega))
  have r1 : f R 1 = a := (application_at F m Y g (yf 1 (by omega)) g1).trans (yf a ad)
  have r2 : f R 2 = f Y φ := application_at F m Y g (yf 2 (by omega)) rfl
  have rd : f R (f B 4) = f Y (f g δ) := application_at F m Y g yd rfl
  have ry := strictLeft F m Y δ φ (by omega) (by omega)
  have r8 := act_strict_below_cap F m Y _ _ d8 (by omega)
  have rn := act_strict_below_cap F m R _ _ n4 (by omega)

  refine ⟨⟨hm,a,δ,b,ξ,ν,g,e,K,X,rfl,gs,R,lo,ad,db,bm,xn,?_,cut,
    g0,g1,ga,es,eb,?_,k0,k1,ka,xx,Xsq,r0,r1,by omega,?_⟩⟩
  · change ν < f B 6; omega
  · change b < u; omega
  · change f R ν < f B 6; omega

variable {F m} {cut n s : Nat}
set_option maxHeartbeats 3000000

section SmallLine

variable (p : Core F m cut)
include p

theorem Core.m9 : 9 ≤ m := (liftRows p.hm).large

theorem Core.live : p.ν < m := p.nc.trans p.cm

theorem Core.big : p.a < p.ξ := p.ad.trans (p.db.trans p.bx)

theorem Core.initial : Lined F m 0 2048 1 p.b := by
  have h9 := p.m9
  have z := liftRows p.hm
  have b1 := act_from_low F m 13 1 496 4 h9 (LowProducts.v13_2 (F 9)) (by decide) (by decide)
  have sm := signature_from_nine m 1 0 h9 (by decide) (by decide)
  have s3 := signature_from_nine m 3 0 h9 (by decide) (by decide)
  have j0 := act_from_low F m 1 0 2 1 h9 (LowProducts.v1_1 (F 9)) (by decide) (by decide)
  have j1 := act_from_low F m 1 1 12 2 h9 (LowProducts.v1_2 (F 9)) (by decide) (by decide)
  have z0 := act_from_low F m 3 0 4 2 h9 ((F 9).mul_one 3) (by decide) (by decide)
  have z2 := act_from_low F m 3 2 464 4 h9 (LowProducts.v3_4 (F 9)) (by decide) (by decide)
  have two : Lined F m 0 2 1 4 :=
    .cons 1 sm j0 j1 (by decide) (.cons 3 s3 z0 z2 (by decide) (.nil (by omega)))
  have b4 := z.a134.trans p.a2.symm
  have am := p.big.trans (p.xn.trans p.live)
  have q := two.map 13 (by rw [b4]; exact am)
  rw [z.a130,b1,b4] at q
  have t : Lined F m 0 8 1 p.a := two.multiply q (by decide)
  have h := t.map p.g (by rw [p.ga];exact p.bx.trans (p.xn.trans p.live))
  rw [p.g0,p.g1,p.ga] at h
  exact t.multiply h (by decide)

/-- Two source rows for turning a line into a grid. The low row D and
the high row R have the same first two images. -/
structure Pair (F : BinaryFamily) (m a x : Nat) : Prop where
  rows : ∃ R D, act F m R 0 = 1 ∧ act F m D 0 = 1 ∧ act F m R 1 = a ∧
    act F m D 1 = a ∧ act F m D a < act F m R 2 ∧ act F m R a = x

theorem Core.pair : Pair F m p.a p.ξ := by
  have lo := p.lo
  have ad := p.ad
  have ef := fun (i : Nat) (hi : i < p.δ) =>
    fixes_below_signature F m p.e i (hi.trans_eq p.es.symm)
  have e0 : f (p.e ⋆ p.g) 0 = 1 := (application_at F m _ _ (ef 0 (by omega)) p.g0).trans (ef 1 (by omega))
  have e1 : f (p.e ⋆ p.g) 1 = p.a := (application_at F m _ _ (ef 1 (by omega)) p.g1).trans (ef _ ad)
  have ea : f (p.e ⋆ p.g) p.a = p.ξ := (application_at F m _ _ (ef _ ad) p.ga).trans p.eb
  refine ⟨_,_,e0,p.g0,e1,p.g1,?_,ea⟩
  rw [p.ga,application_at F m _ _ (ef 2 (by omega)) rfl]
  exact p.eg2

omit p
variable {a u : Nat} (pair : Pair F m a u)
include pair

theorem Pair.map (P : Nat) (fixP : ∀ i, i ≤ 2 → f P i = i)
    (big : 2 < a) (live : f P u < m) : Pair F m (f P a) (f P u) := by
  obtain ⟨R,D,r0,d0,r1,d1,lt,ra⟩ := pair.rows
  refine ⟨P ⋆ R,P ⋆ D,?_,?_,?_,?_,?_,?_⟩
  · exact (application_at F m _ _ (fixP _ (by decide)) r0).trans (fixP _ (by decide))
  · exact (application_at F m _ _ (fixP _ (by decide)) d0).trans (fixP _ (by decide))
  · exact application_at F m _ _ (fixP _ (by decide)) r1
  · exact application_at F m _ _ (fixP _ (by decide)) d1
  · have le := act_mono F m R big.le
    rw [ra] at le
    rw [act_application,application_at F m P R (fixP 2 (by decide)) rfl]
    exact act_strict_below_cap F m P _ _ lt ((act_mono F m P le).trans_lt live)
  · rw [act_application,ra]

variable (big : 2 < a) (au : a < u)
include big au

private theorem extendLine {x : Nat → Nat} {i j : Nat} (h : PreparedGrid F m n x)
    (P : Nat) (ps : σ P = a) (pa : f P a = i) (pi : f P i = j)
    (wide : u < i) (jm : j < m) (before : x n < i) :
    ∃ y, PreparedGrid F m (n+1) y ∧ y (n+1) < j := by
  have im : f P i < m := pi.symm ▸ jm
  have pf := fun (i : Nat) (hi : i ≤ 2) =>
    fixes_below_signature F m P i (by omega)
  have pi' := act_strict_below_cap F m P _ _ wide im
  obtain ⟨R,D,r0,d0,r1,d1,gt,ri⟩ := (pair.map P pf big (pi'.trans im)).rows
  rw [pa] at r1 d1 gt ri
  have rl : f R i < j := ri.trans_lt (pi'.trans_eq pi)
  have endlt := (act_strict_below_cap F m R _ _ before (rl.trans jm)).trans rl
  rw [←r1] at gt
  refine ⟨_,PreparedGrid.push h R D r0 d0 (d1.trans r1.symm) (by omega) gt
     (endlt.trans jm),endlt⟩

private theorem buildLine {k i j : Nat} {x : Nat → Nat} (t : Lined F m a k i j)
    (large : u < i) (h : PreparedGrid F m n x) (before : x n < i) :
    ∃ y, PreparedGrid F m (n+k) y ∧ y (n+k) < j := by
  induction t generalizing n x with
  | nil _ => exact ⟨x,h,before⟩
  | @cons k i j l P ps pa pi ij rest ih =>
    have jm := Nat.lt_of_le_of_lt rest.endpoints.1 rest.endpoints.2
    obtain ⟨y,hy,ye⟩ := extendLine pair big au h P ps pa pi large jm before
    rw [show n + (k+1) = n+1+k by omega]
    exact ih (large.trans ij) hy ye

/-- Convert a line of n links to a grid of n intervals below its endpoint. -/
theorem Pair.ofLine {i j : Nat} (t : Lined F m a n i j) (large : u < i) :
    ∃ y, GridSeed F m n y ∧ y n < j := by
  obtain ⟨e,l⟩ := t.endpoints
  obtain ⟨x,g,xe⟩ := buildLine pair big au t large (PreparedGrid.start F (m := m) (by omega)) (by omega)
  rw [Nat.zero_add] at g xe
  exact ⟨x,g.toGridSeed,xe⟩

end SmallLine

section SmallScale

variable (p : Core F m cut)
def mid := f p.K p.b
def upper := f p.K p.ξ
def last := f p.K (mid p)

include p

theorem Core.ks : σ p.K = 0 := by
  by_contra nh
  have := fixes_below_signature F m p.K 0 (by omega)
  have := p.k0
  have := p.lo
  omega

theorem Core.closure (i : Nat) (hi : i < p.ξ) : f p.K (f p.K i) < p.ν := by
  have lt := act_strict_below_cap F m p.X _ _ hi (by rw [p.xx]; exact p.live)
  rw [p.xx] at lt
  rwa [congruent_read F m p.sq lt,act_composition] at lt

theorem Core.lastν : last p < p.ν := p.closure _ p.bx

theorem Core.bounds : p.ξ < mid p ∧ mid p < upper p ∧ upper p < last p := by
  have lo := p.ad.trans p.db
  have u := p.closure _ p.big
  rw [p.ka] at u
  have mU := u.trans p.live
  have t := act_strict_below_cap F m p.K p.b p.ξ p.bx mU
  have q := act_strict_below_cap F m p.K p.a p.b lo (t.trans mU)
  rw [p.ka] at q
  exact ⟨q,t,act_strict_below_cap F m p.K _ _ q (p.lastν.trans p.live)⟩

theorem Core.midM : mid p < m :=
    p.bounds.2.1.trans (p.bounds.2.2.trans (p.lastν.trans p.live))

theorem Core.shiftPair : Pair F m p.b (mid p) := by
  let U := p.K ⋆ p.g
  have su : σ U = p.a := by unfold U; rw [signature_mul,p.sg,p.k0]
  have ua : f U p.a = p.b := (application_at F m _ _ p.k0 p.g0).trans p.k1
  have ux : f U p.ξ = mid p := application_at F m _ _ p.ka p.ga
  have lo := p.lo
  have next := p.pair.map U (fun _ _ => fixes_below_signature _ _ _ _ (by omega)) (by omega)
    (ux.trans_lt p.midM)
  rw [ua,ux] at next
  exact next

/- A line for the first seed and a transport for the second seed.
The transported line has root b, because (V * K)(0) = V(a) = b. -/
set_option exponentiation.threshold 2048 in
theorem Core.scales :
    (∃ y, Lined F m p.a (1 * 2^2048 - 1) (mid p) y ∧ y < upper p) ∧
    (∃ H, f H 0 = p.b ∧ f H 1 = upper p ∧ f H (upper p) < last p) := by
  let M := p.K ⋆ p.K
  let U := p.K ⋆ p.g
  let P := M ⋆ U
  let D := P ⋆ p.K
  let E := D ⋆ p.g
  let B := E ⋆ p.K
  let V := P ⋆ E
  let H := V ⋆ p.K
  have ma : f M p.a = p.ξ := (application_at F m _ _ p.k0 p.k0).trans p.ka
  have mb : f M p.b = mid p := application_at F m _ _ p.k1 p.k1
  have mx : f M p.ξ = upper p := application_at F m _ _ p.ka p.ka
  have mt : f M (mid p) = last p := act_application F m p.K p.K p.b
  have su : σ U = p.a := by unfold U; rw [signature_mul,p.sg,p.k0]
  have ua : f U p.a = p.b := (application_at F m _ _ p.k0 p.g0).trans p.k1
  have ub : f U p.b = p.ξ := (application_at F m _ _ p.k1 p.g1).trans p.ka
  have ux : f U p.ξ = mid p := application_at F m _ _ p.ka p.ga
  have sp : σ P = p.ξ := by unfold P;rw [signature_mul,su,ma]
  have px : f P p.ξ = mid p := (application_at F m _ _ ma ua).trans mb
  have pt : f P (mid p) = upper p := (application_at F m _ _ mb ub).trans mx
  have pu : f P (upper p) = last p := (application_at F m _ _ mx ux).trans mt
  obtain ⟨xt,tu,uv⟩ := p.bounds
  have lo := p.lo
  have ab := p.ad.trans p.db
  have bx := p.bx
  have pf (i : Nat) (hi : i ≤ p.b) := fixes_below_signature F m P i (by omega)
  have d0 : f D 0 = p.a := (application_at F m _ _ (pf 0 (by omega)) p.k0).trans (pf _ ab.le)
  have d1 : f D 1 = p.b := (application_at F m _ _ (pf 1 (by omega)) p.k1).trans (pf _ le_rfl)
  have da : f D p.a = mid p := (application_at F m _ _ (pf _ ab.le) p.ka).trans px
  have db : f D p.b = upper p := (application_at F m _ _ (pf _ le_rfl) rfl).trans pt
  have es : σ E = p.a := by unfold E;rw [signature_mul,p.sg,d0]
  have ea : f E p.a = p.b := (application_at F m _ _ d0 p.g0).trans d1
  have eb : f E p.b = mid p := (application_at F m _ _ d1 p.g1).trans da
  have et : f E (mid p) = upper p := (application_at F m _ _ da p.ga).trans db
  have ef (i : Nat) (hi : i < p.a) := fixes_below_signature F m E i (by omega)
  have b0 : f B 0 = p.b := (application_at F m _ _ (ef _ (by omega)) p.k0).trans ea
  have b1 : f B 1 = mid p := (application_at F m _ _ (ef _ (by omega)) p.k1).trans eb
  have bt : f B (mid p) = upper p := (application_at F m _ _ eb rfl).trans et
  have vs : σ V = p.a := by unfold V;rw [signature_mul,es,pf _ ab.le]
  have va : f V p.a = p.b := (application_at F m _ _ (pf _ ab.le) ea).trans (pf _ le_rfl)
  have vb : f V p.b = upper p := (application_at F m _ _ (pf _ le_rfl) eb).trans pt
  have vu : f V (upper p) = last p := (application_at F m _ _ pt et).trans pu
  have vf (i : Nat) (hi : i < p.a) := fixes_below_signature F m V i (by omega)
  have h0 : f H 0 = p.b := (application_at F m _ _ (vf _ (by omega)) p.k0).trans va
  have h1 : f H 1 = upper p := (application_at F m _ _ (vf _ (by omega)) p.k1).trans vb
  have ht : f H (upper p) = f V (mid p) := application_at F m _ _ vb rfl
  have vm := p.lastν.trans p.live
  have top : f V (upper p) < m := vu.trans_lt vm
  have bl : f B p.b < upper p := (act_strict_below_cap F m B _ _
    (bx.trans xt) (bt.trans_lt (uv.trans vm))).trans_eq bt
  have first : Lined F m p.a 1 p.b (mid p) :=
    .cons E es ea eb (bx.trans xt) (.nil p.midM)
  have high := p.initial.map B (bl.trans (uv.trans vm))
  rw [b0,b1] at high
  exact ⟨⟨_,Lined.multiply_tail (t:=0) first (.nil p.midM) high ab,bl⟩,
    H,h0,h1,ht.trans_lt ((act_strict_below_cap F m V _ _ tu top).trans_eq vu)⟩

end SmallScale

section SmallProject

/-! Projection of an entire diagram, including the two simultaneous
readouts. All referenced ordinals must be below the new cap. -/
variable {c : Nat}

theorem downSig {a x : Nat} (cm : c ≤ m)
    (e : signature m a = x) (sm : x < c) : signature c a = x := by
  have eq (i) (lo : i ≤ c) : i ≤ signature c a ↔ i ≤ signature m a :=
    (le_signature _ _ _ lo).trans (le_signature _ _ _ (lo.trans cm)).symm
  have t := (eq x sm.le).mpr e.ge
  have u := (eq (x+1) sm).not.mpr (Nat.not_le.mpr (show signature m a < x+1 by omega))
  omega

theorem downAct {a x y : Nat} (cm : c ≤ m)
    (e : act F m a x = y) (sm : y < c) : act F c a x = y := by
  have eq (i) (lo : i ≤ c) : i ≤ act F c a x ↔ i ≤ act F m a x :=
    (le_act_iff _ _ _ _ _ lo).trans (le_act_iff _ _ _ _ _ (lo.trans cm)).symm
  have t := (eq y sm.le).mpr e.ge
  have u := (eq (y+1) sm).not.mpr (Nat.not_le.mpr (show act F m a x < y+1 by omega))
  omega

theorem downProd {a b x y : Nat} (cm : c ≤ m)
    (e : act F m ((F m).mul a b) x = y) (sm : y < c) :
    act F c ((F c).mul a b) x = y := by
  have same : congruent m c ((F m).mul a b) ((F c).mul a b) := by
    rw [congruent,Nat.min_eq_left cm,(F m).projection (F c) (Nat.pow_dvd_pow 2 cm),
      Nat.mod_eq_of_lt ((F c).mul_lt _ _)]
  have z := congruent_read F m (x:=x) same (e.trans_lt sm)
  exact downAct cm (z.symm.trans e) sm

theorem downWindow (cm : c ≤ m) (sn : s < n)
    (z : Nat → Nat) (v q w τ r Y G : Nat) (z0 : z n < c)
    (g : Grid F m n z)
    (whole : 0 < v ∧ v < q ∧ q < w ∧ w < τ ∧ τ < r ∧ r < z 0 ∧
      signature m Y = 0 ∧ act F m Y 0 = q ∧ act F m Y v = w ∧
      act F m Y q = τ ∧ act F m Y w = r ∧ signature m G = r ∧
      act F m G r = z 0 ∧ act F m Y r = z 0 ∧
      ∀ i, i < s → act F m ((F m).mul G Y) (z i) = act F m G (z i) ∧
        act F m ((F m).mul G G) (z i) = act F m G (z i) ∧ act F m G (z i) < z s) :
    Diagram F c n s := by
  obtain ⟨a,b,d,e,ltR,h,sy,y0,yv,yq,yw,sg,gr,yr,read⟩ := whole
  have cap (i) (le : i ≤ n) : z i < c := (g.mono le le_rfl).trans_lt z0
  have zr := cap 0 (Nat.zero_le _)
  refine ⟨z,v,q,w,τ,r,Y,G,⟨g.strict,z0,?_⟩,a,b,d,e,ltR,h,downSig cm sy (by omega),
    downAct cm y0 (by omega),downAct cm yv (by omega),downAct cm yq (by omega),
    downAct cm yw (by omega),downSig cm sg (by omega),
    downAct cm gr zr,downAct cm yr zr,?_⟩
  · intro i j k l ij jk kl ln
    obtain ⟨u,ui,uj,uk,ul⟩ := g.four ij jk kl ln
    exact ⟨u,downSig cm ui (cap _ (by omega)),downAct cm uj (cap _ (by omega)),
      downAct cm uk (cap _ (by omega)),downAct cm ul (cap _ ln)⟩
  · intro i lt
    obtain ⟨a1,a2,hg⟩ := read i lt
    have l := hg.trans (cap _ sn.le)
    have same := downAct (F:=F) (a:=G) (x:=z i) cm rfl l
    rw [same]
    exact ⟨downProd cm a1 l,downProd cm a2 l,hg⟩

end SmallProject

section SmallRelay

variable (p : Core F m cut)

structure Relays (V L k : Nat) : Prop where
  bk : p.b < k
  kx : k < p.ξ
  s : σ V = 1
  v1 : f V 1 = p.b
  vb : f V p.b = k
  l0 : f L 0 = p.b
  l1 : f L 1 = k
  la : f L p.a = p.ξ

theorem Core.relays : ∃ V L k, Relays p V L k := by
  let U := p.K ⋆ p.g
  let W := U ⋆ p.g
  let V := W ⋆ p.g
  let k := f W p.a
  have su : σ U = p.a := by unfold U; rw [signature_mul,p.sg,p.k0]
  have ua : f U p.a = p.b := (application_at F m _ _ p.k0 p.g0).trans p.k1
  have ub : f U p.b = p.ξ := (application_at F m _ _ p.k1 p.g1).trans p.ka
  have lo := p.lo
  have ab := p.ad.trans p.db
  have uf := fun (i : Nat) (hi : i < p.a) =>
    fixes_below_signature F m U i (hi.trans_eq su.symm)
  have w0 : f W 0 = 1 := (application_at F m _ _ (uf 0 (by omega)) p.g0).trans (uf 1 (by omega))
  have w1 : f W 1 = p.b := (application_at F m _ _ (uf 1 (by omega)) p.g1).trans ua
  have wb : f W p.b = p.ξ := (application_at F m _ _ ua p.ga).trans ub
  have kx : k < p.ξ := (act_strict_below_cap F m W _ _ ab (wb.trans_lt (p.xn.trans p.live))).trans_eq wb
  have bk : p.b < k := w1.symm.trans_lt
    (act_strict_below_cap F m W _ _ (by omega) (kx.trans (p.xn.trans p.live)))
  have sv : σ V = 1 := by unfold V; rw [signature_mul,p.sg,w0]
  have v1 : f V 1 = p.b := (application_at F m _ _ w0 p.g0).trans w1
  have vb : f V p.b = k := application_at F m _ _ w1 p.g1
  have vk : f V k = p.ξ := (application_at F m W p.g rfl p.ga).trans wb
  refine ⟨V,V ⊚ W,k,bk,kx,sv,v1,vb,?_,?_,?_⟩
  · rw [act_composition,w0,v1]
  · rw [act_composition,w1,vb]
  · rw [act_composition]; exact vk

variable {V L k : Nat}

theorem dual (h : Relays p V L k) (H b : Nat)
    (zero : f H 0 = 0) (room : f H p.ν < m) (gap : b < f H p.a)
    (compress : ∀ x, x < f H 1 → f (H ⋆ p.g) x < b) :
    let P := H ⋆ p.g
    let Y := H ⋆ p.K
    let U := H ⋆ V
    let G := Y ⋆ (Y ⋆ U)
    let Z := (H ⋆ p.X) ⊚ (H ⋆ L)
    let r := f Y (f Y (f H 1))
    σ G = r ∧ f G r = f Z 0 ∧ f Y r = f Z 0 ∧ f Z (f H p.a) = f H p.ν ∧
    ∀ x, x < f H 1 →
      f (G ⋆ Y) (f Z x) = f G (f Z x) ∧
      f (G ⋆ G) (f Z x) = f G (f Z x) ∧
      f G (f Z x) = f Z (f P x) ∧ f G (f Z x) < f Z b ∧
      (∃ a, f G a = f Z x ∧ f Y a = f Z x) := by
  intro P Y U G Z r
  let M := H ⋆ L
  have l0 := h.l0
  have l1 := h.l1
  have l2 := h.la
  have bk := h.bk
  have kx := h.kx
  have xν := p.xn
  have lo := p.lo
  have ax := p.big
  have j0 := act_from_low F m 1 0 2 1 p.m9 (LowProducts.v1_1 (F 9)) (by decide) (by decide)
  have below := p.live
  have e4 := boundary (i:=p.b) (by omega) j0
  have e16 := boundary (i:=k) (by omega) j0
  have cap (i : Nat) (hi : i ≤ p.ν) := Nat.lt_of_le_of_lt (act_mono F m H hi) room
  have pos := act_strict_below_cap F m H 1 p.a (by omega) (cap p.a (by omega))
  have z2 : f Z (f H p.a) = f H p.ν := by
    unfold Z
    rw [act_composition,act_application,l2,act_application,p.xx]
  have live : f Z (f H p.a) < m := by omega
  have zz (x : Nat) (hx : x < f H p.a) : f Z x = f Y (f Y (f M x)) := by
    have hlt := act_strict_below_cap F m Z x _ hx live
    rw [z2] at hlt
    have same := congruent_transport F m p.sq H
    rw [(F m).mul_comp] at same
    unfold Z at hlt ⊢
    rw [act_composition] at hlt ⊢
    rw [congruent_read F m same hlt,act_composition]
  have gr (x : Nat) : f G (f Y (f Y x)) = f Y (f Y (f U x)) := by
    unfold G
    rw [act_application,act_application]
  have m0 : f M 0 = f H p.b := by
    have a := act_application F m H L 0
    rw [zero,l0] at a
    exact a
  have z0 := zz 0 (by omega)
  rw [m0] at z0
  have yt : f Y (f H 1) = f H p.b := by unfold Y; rw [act_application,p.k1]
  have ut : f U (f H 1) = f H p.b := by unfold U; rw [act_application,h.v1]
  refine ⟨?_,?_,?_,z2,?_⟩
  · unfold G U r
    rw [signature_mul,signature_mul,signature_mul,h.s]
  · unfold r
    rw [gr,ut,z0]
  · unfold r
    rw [yt,z0]
  intro x hx
  have a : f M x = f U (f P x) := by
    have j := low (a:=L) (b:=V ⊚ p.g) (by omega) l0
      (by rw [act_composition,p.g0,h.v1]) e4 (cap (p.b+1) (by omega)) hx
    rw [(F m).mul_comp,act_composition] at j
    exact j
  have b' : f M x = f Y (f P x) := by
    have j := low (a:=L) (b:=p.K ⊚ p.g) (by omega) l0
      (by rw [act_composition,p.g0,p.k1]) e4 (cap (p.b+1) (by omega)) hx
    rw [(F m).mul_comp,act_composition] at j
    exact j
  have c : f U (f M x) = f M (f P x) := by
    have j := low (i:=k) (a:=V ⊚ L) (b:=L ⊚ p.g) (by omega)
      (by rw [act_composition,l0,h.vb]) (by rw [act_composition,p.g0,l1])
      e16 (cap (k+1) (by omega)) hx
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

end SmallRelay

section SmallSeed

open Hierarchy

/-- A line of 2^2048 - 1 links is available before the final
transport.  Use an exponent at most 2^2046, leaving the last
few links free for the decoder. -/
def types : Nat := 2^2046

set_option exponentiation.threshold 2048 in
private theorem length_margin :
    idx (types+2)+32 ≤ 1 * 2^2048-1 ∧ 65535 ≤ idx (types+2) := by
  unfold idx types
  decide

set_option exponentiation.threshold 2048 in
private theorem Core.seed (p : Core F m cut) {B : Nat} (hn : n ≤ bill B) (limit : B ≤ symbolLimit) :
    ∃ x, GridSeed F m (n+4) x ∧ x (n+4) < last p := by
  obtain ⟨⟨y,ll,yy⟩,H,h0,h1,hA⟩ := p.scales
  have lo := p.lo
  obtain ⟨xt,tu,uv⟩ := p.bounds
  obtain ⟨x,g,sm⟩ := p.pair.ofLine (by omega) p.big ll xt
  let j := idx (types+2)
  have margin : j+32 ≤ 1 * 2^2048-1 := length_margin.1
  have sj : 65535 ≤ j := length_margin.2
  have sl : 65535 ≤ 1 * 2^2048-1 := by omega
  have t0 : types < coords x 0 := by
    have e : 65536 ≤ x 18 :=
      (show 2^16 ≤ 2^x 16 from Nat.pow_le_pow_right (by decide) (g.index_le (by omega))).trans
        (g.gap (i:=15) (by decide) (by omega))
    have ht : types ≤ x 20 :=
      (Nat.pow_le_pow_right (n:=2) (by decide) (show 2046 ≤ x 18 by omega)).trans
        (g.gap (i:=17) (by decide) (by omega))
    exact ht.trans_lt (g.strict (by decide : 20 < 124) (by omega : 124 ≤ 1*2^2048-1))
  have enough : symbolLimit < x j := by
    have a : level types types < x j := level_lt (g.trim (show j ≤ 1 * 2^2048-1 by omega)) le_rfl t0
    rw [level_eq] at a
    have big : allowance < x j :=
      ((Nat.pow_le_pow_right (n:=2) (by decide) (g.index_le (by omega : 257 ≤ 1 * 2^2048-1))).trans
        (g.gap (i:=256) (by decide) (by omega))).trans_lt (g.strict (by omega : 259 < j) (by omega))
    exact max_lt big a
  have paid : bill B ≤ x (j+16) :=
    g.price16 (by omega : 100 ≤ j) (by omega) (limit.trans enough.le) le_rfl le_rfl
  obtain ⟨t,z,line,room,cap⟩ := g.lowLine (by omega : 2 < j+20) (by omega)
  have live := cap.trans_lt ((g.mono (by omega) le_rfl).trans_lt (sm.trans yy))
  have cmp := act_strict_below_cap F m H _ _ live (hA.trans (p.lastν.trans p.live))
  have mapped := line.map H (cmp.trans (hA.trans (p.lastν.trans p.live)))
  rw [h0,h1] at mapped
  have ab := p.ad.trans p.db
  obtain ⟨w,v,b⟩ := p.shiftPair.ofLine (by omega) (p.bx.trans xt) mapped tu
  have h₁ := g.strict (by omega : j+16 < j+17) (by omega)
  have h₂ := g.strict (by omega : j+17 < j+18) (by omega)
  have h₃ := g.strict (by omega : j+18 < j+19) (by omega)
  have h₄ := g.strict (by omega : j+19 < j+20) (by omega)
  have fit : n+4 ≤ t := by omega
  exact ⟨w,v.trim fit,(v.mono fit le_rfl).trans_lt (b.trans (cmp.trans hA))⟩

end SmallSeed

section SmallGrid

variable (p : Core F m cut)

theorem splitLow {A B a b c d ν : Nat}
    (a0 : f A 0 = 0) (a1 : f A 1 = a) (a2 : f A p.a = b)
    (sm : b < m) (ab : a < b) (ac : f A ν < c) (bs : σ B = b) (bc : f B b = c)
    (bd : f B c = d) (dm : d < m)  :
    let H := B ⊚ A
    f H 0 = 0 ∧ f H 1 = a ∧ f H p.a = c ∧ f H ν < d ∧
    ∀ x, x < a → f (H ⋆ p.g) x < b := by
  intro H
  have g := act_strict_below_cap F m B _ _ ac (by omega)
  have j : f (A ⋆ p.g) a = b := by rw [←a1,act_application,p.g1,a2]
  unfold H
  simp only [act_composition,a0,a1,a2,bc,(F m).comp_mul]
  refine ⟨fixes_below_signature F m B _ (by omega),fixes_below_signature F m B _ (by omega),
    trivial,by omega,?_⟩
  intro x hx
  have u := act_strict_below_cap F m (A ⋆ p.g) _ _ hx (by omega)
  have eq := act_application F m B (A ⋆ p.g) x
  rw [fixes_below_signature F m B x (by omega),
    fixes_below_signature F m B _ (by omega : f (A ⋆ p.g) x < σ B)] at eq
  omega

theorem windowLow (H : Nat) (hz : f H 0 = 0) (live : f H p.ν < m) :
    let Y := H ⋆ p.K
    let v := f H 1
    let q := f H p.a
    let w := f H p.b
    let τ := f H p.ξ
    let r := f Y (f Y v)
    0 < v ∧ v < q ∧ q < w ∧ w < τ ∧ τ < r ∧ r < f Y τ ∧
    f Y 0 = q ∧ f Y v = w ∧ f Y q = τ ∧ f Y w = r ∧ σ Y = 0 := by
  intro Y v q w τ r
  obtain ⟨xt,tu,uc⟩ := p.bounds
  have cm := p.lastν
  have ab := p.ad.trans p.db
  have bx := p.bx
  have lo := p.lo
  have inc (i j : Nat) (ij : i < j) (cap : j ≤ p.ν) :=
    act_strict_below_cap F m H i j ij ((act_mono F m H cap).trans_lt live)
  have y0 : f Y 0 = q := application_at F m _ _ hz p.k0
  have t : f Y v = w := by unfold Y v;rw [act_application,p.k1]
  have t2 : f Y q = τ := by unfold Y q;rw [act_application,p.ka]
  have t3 : f Y w = r := by unfold r;rw [t]
  have eq : r = f H (mid p) := by rw [←t3];exact act_application ..
  have yτ : f Y τ = f H (upper p) := act_application ..
  have pos := inc 0 1 (by decide) (by omega)
  rw [hz] at pos
  refine ⟨pos,inc 1 p.a (by omega) (by omega),inc _ _ ab (by omega),
    inc _ _ bx (by omega),?_,?_,y0,t,t2,t3,?_⟩
  · rw [eq]; exact inc _ _ xt (by omega)
  · rw [eq,yτ];exact inc _ _ tu (by omega)
  · unfold Y;rw [signature_mul,p.ks,hz]

theorem gridLow {u t : Nat → Nat} {R : Nat} (lo : 2 ≤ s) (hi : s < n)
    (r0 : f R 0 = 1) (r1 : f R 1 = p.a) (r2 : p.ν < f R 2)
    (t0 : t 0 = 0) (tr : ∀ i, i ≤ n+3 → t (i+1) = f R (u i))
    (inc : ∀ i j, i < j → j ≤ n+4 → t i < t j)
    (cap : t (n+4) < m) (four : Four F m (n+1) t)
    (orbit : Four F m (n+3) u)
    (interp : ∃ I, f I 0 = u (s-1) ∧ f I 1 = u s ∧ f I 2 < u (s+1)) :
    ∃ (z : Nat → Nat) (v q w τ r Y G : Nat),
      (∀ i j, i < j → j ≤ n → z i < z j) ∧ z n < t (n+4) ∧ Four F m n z ∧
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
  have a2 : f A p.a = t (s+1) := by
    have w := act_application F m R I 1
    rw [r1,i1,←tr s (by omega)] at w
    exact w
  have ac : f A p.ν < t (n+2) := by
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
  have g := splitLow p a0 a1 a2 (tm _ (by omega))
    (inc _ _ (by omega) (by omega)) ac bs bc bd (tm _ (by omega))
  obtain ⟨hz,h1,h2,hv,short⟩ := g
  have room : f H p.ν < m := Nat.lt_trans hv (tm _ (by omega))
  have htwo : f H p.a = t (n+2) := h2
  have hone : f H 1 = t s := h1
  obtain ⟨V,L,k,h⟩ := p.relays
  let Y := H ⋆ p.K
  let G := Y ⋆ (Y ⋆ (H ⋆ V))
  let Z := (H ⋆ p.X) ⊚ (H ⋆ L)
  let r := f Y (f Y (f H 1))
  let z (i : Nat) := f Z (t (skip s i))
  have below : t (s+1) < f H p.a := by rw [htwo];exact inc _ _ (by omega) (by omega)
  have core := dual p h H (t (s+1)) hz room below (by rw [hone];exact short)
  obtain ⟨gs,gr,yr,endpt,common⟩ := core
  have top : f Z (f H p.a) < m := by rw [show f Z (f H p.a) = f H p.ν from endpt];exact room
  have lift (i : Nat) (l : i ≤ n+1) : f Z (t i) < m := by
    have v : t i < f H p.a := by rw [htwo];exact inc _ _ (by omega) (by omega)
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
  obtain ⟨v0,vq,qw,wτ,τr,rL,y0,yv,yq,yw,ys⟩ := windowLow p H hz room
  have ly : f Y (f H p.ξ) < f Y r := act_strict_below_cap F m Y _ _ τr
    (by rw [show f Y r = f Z 0 from yr,←start]; exact lift _ (last 0 (Nat.zero_le _)))
  have topn : z n < t (n+4) := by
    have le := last n (Nat.le_refl _)
    have i : t (skip s n) < f H p.a := by
      rw [htwo]; exact inc _ _ (by omega) (by omega)
    have i' : f Z (f H p.a) < t (n+3) := by
      rw [show f Z (f H p.a) = f H p.ν from endpt]; exact hv
    exact (act_strict_below_cap F m Z _ _ i top).trans
      (i'.trans (inc _ _ (by omega) (by omega)))
  refine ⟨z,_,_,_,_,r,Y,G,?_,topn,zfour,v0,vq,qw,wτ,τr,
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

def roof := f p.R (last p)

theorem Core.roofLt : roof p < cut :=
  (act_mono F m p.R p.lastν.le).trans_lt p.rn

theorem Core.project {c : Nat} (cm : c ≤ m) (lc : roof p ≤ c)
    (hn : n ≤ gridLimit) (lo : 2 ≤ s) (hi : s < n) : Diagram F c n s := by
  obtain ⟨u,g,sm⟩ := p.seed (B := symbolLimit) hn le_rfl
  have z := p.lastν
  have l := p.live
  have b := p.bx.trans p.xn
  have gap : f p.g (f p.R 1) < f p.R 2 := by rw [p.r1,p.ga];exact b.trans p.r2
  have live := (act_mono F m p.R (sm.trans z).le).trans_lt (p.rn.trans p.cm)
  have t := (g.pushGrid p.R p.g p.r0 p.g0 (p.g1.trans p.r1.symm) gap live).restrict
    (Nat.le_succ (n+4))
  have inp := g.interp (j := s-1) (k := s) (by omega) (by omega)
  let y := fun i => if i = 0 then 0 else f p.R (u (i-1))
  have move : ∀ i, i ≤ n+3 → y (i+1) = f p.R (u i) := by intro i _; simp [y]
  have L : Four F m (n+1) y :=
    fun _ _ _ _ i j k h => t.four i j k (by omega)
  have U : Four F m (n+3) u :=
    fun _ _ _ _ i j k h => g.four i j k (by omega)
  obtain ⟨z,v,q,w,τ,r,Y,G,inc,cap,orbit,rest⟩ := gridLow p lo hi p.r0 p.r1 p.r2
    (show y 0 = 0 from rfl) move (fun _ _ i j => t.strict i j) t.cap L U inp
  have liveR := p.roofLt.trans p.cm
  have low : y (n+4) < roof p := by
    rw [move (n+3) (by omega)]
    exact act_strict_below_cap F m p.R _ _
      ((g.mono (by omega : n+3 ≤ n+4) le_rfl).trans_lt sm) liveR
  exact downWindow cm hi z v q w τ r Y G ((cap.trans low).trans_le lc)
    ⟨fun {i j} => inc i j, cap.trans (low.trans liveR), fun {i j k l} => orbit i j k l⟩ rest

theorem belowBound (hm : PeriodAtLeast32 (F m)) (hb : bound F m < m) :
    ∃ c, c < bound F m ∧ (∀ {n s}, n ≤ gridLimit → 2 ≤ s → s < n → Diagram F c n s) := by
  obtain ⟨p⟩ := makeCore F m hm hb
  exact ⟨roof p, p.roofLt, fun hn lo hi =>
    p.project (p.roofLt.trans hb).le le_rfl hn lo hi⟩

end SmallGrid

end Lower.Two.Small
end Q5Bounds.Q5
