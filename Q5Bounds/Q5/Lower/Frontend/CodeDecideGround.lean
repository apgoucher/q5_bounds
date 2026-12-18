import Q5Bounds.Q5.Lower.Frontend.CodeDecideChecks

/-! # Comparing the children of two consecutive ground checks -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open Atoms.EqLogic (renEq eqDepth)
variable {b c u : Fin n}

theorem emptyCheck (C : Children Γ w) (chk : Pf Γ (checkAt y a) 512)
    (h : Pf Γ (empty a) 256) : EmptyAt Γ w y := by
  intro m Δ f i p z v act
  have q := C i p (f y) (f a) z v (carryCheck i chk) act
  let pair := andF (HF.Formula.mem 0 (f a).succ) (checkAt z.succ 0)
  have g : Pf (pair :: Δ.map (rename Fin.succ)) pair 0 := get List.mem_cons_self
  have r : price pair ≤ K := by
    have s := childPrice z (f a)
    rw [price,childAt,depth_ex] at s
    unfold pair price; omega
  have e : Pf Δ (empty (f a)) 256 := carry i h
  have n : Pf (Δ.map (rename Fin.succ)) (N (.mem 0 (f a).succ)) 258 :=
    e.fresh.enlarge (max_le le_rfl (by change 32 ≤ K; decide)) le_rfl
  have b := ap (n.weaken (fun _ h => .tail pair h)) (g.left r)
  exact pad (q.exE (q:=.bot) b (childPrice z (f a)) (by change 24+64 ≤ K; decide))
    (by decide)

theorem successorTest (s : Pf Γ (successor a b) 256) (c : Fin n) :
    Pf Γ ((HF.Formula.mem c b).imp (orF (.mem c a) (.eq c a))) 282 ∧
    Pf Γ ((orF (.mem c a) (.eq c a)).imp (.mem c b)) 282 := by
  have k := (s.allE c).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have g : Pf Γ (andF ((HF.Formula.mem c b).imp (orF (.mem c a) (.eq c a)))
      ((orF (.mem c a) (.eq c a)).imp (.mem c b))) 258 := k
  exact ⟨g.left (of_decide_eq_true rfl),g.right (of_decide_eq_true rfl)⟩

theorem selfMember (E : Order.EqEnv Γ) (s : Pf Γ (successor a b) 256) :
    Pf Γ (.mem a b) 512 := by
  have r : Pf Γ (orF (.mem a a) (.eq a a)) 4 := by
    have k := (E.push (N (.mem a a))).refl a
    exact k.impI.enlarge (max_le le_rfl (by change 32 ≤ K; decide)) le_rfl
  exact pad (ap (successorTest s a).2 r) (by decide)

theorem oldMember (s : Pf Γ (successor a b) 256)
    (m : Pf Γ (.mem c a) 24) : Pf Γ (.mem c b) 512 := by
  let D := N (.eq c a) :: N (.mem c a) :: Γ
  have h : Pf D (N (.mem c a)) 0 := get (.tail _ List.mem_cons_self)
  have bad := ap h (m.weaken (fun _ i => .tail _ (.tail _ i)))
  have r : Pf Γ (orF (.mem c a) (.eq c a)) 37 := by
    apply bad.impI.classical.impI.enlarge _ le_rfl
    simp only [price,depth,K]; omega
  exact pad (ap (successorTest s c).2 r) (by decide)

private theorem substitutePair (E : Order.EqEnv Γ) (φ : HF.Formula 3) (b : depth φ ≤ 430)
    (c' : Pf Γ (rename (three x c c) φ) 512) (ca : Pf Γ (.eq c a) (J+10)) :
    Pf Γ (rename (three x a a) φ) (J+5500) := by
  have h : ∀ i, Pf Γ (.eq (three x c c i) (three x a a i)) (J+10) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact pad (E.refl x) (by decide)
    · exact ca
    · exact ca
  have s := E.substitute φ (b.trans (by decide)) (three x c c) (three x a a) h
  exact pad (ap s c') (by unfold J; omega)

private theorem moveCheck (E : Order.EqEnv Γ) (c' : Pf Γ (checkAt x c) 512)
    (ca : Pf Γ (.eq c a) (J+10)) : Pf Γ (checkAt x a) (J+5500) :=
  substitutePair (x:=x) (c:=c) (a:=a) E _ GraphKit.Checks.small c' ca

attribute [local irreducible] checkAt

theorem checkedEqual (E : Order.EqEnv Γ) (u' : Unique Γ) (c' : Pf Γ (checkAt x c) 512)
    (a' : Pf Γ (checkAt y a) 512) (ca : Pf Γ (.eq c a) (J+10)) :
    Pf Γ (.eq x y) (J+6000) := by
  have chk := moveCheck E c' ca
  have i := addContext Γ (checkAt x a)
  have e := u' i a x y (get List.mem_cons_self) (carryCheck i a')
  apply (chk.cut e).enlarge _ (by omega)
  have r := checkDepth x a
  simp only [price,depth,K]; omega

theorem toForced (E : Order.EqEnv Γ) (A : Foundation.Data Γ w) (v : Pf Γ (valid w p) 512)
    (h : Pf Γ (.eq x y) (J+6000)) : Pf Γ (eqAt w p x y) (J+8000) := by
  have eqs : ∀ i, Pf Γ (.eq (atSlot x i) (atSlot y i)) (J+6000) := by
    refine Fin.cases h (fun j => ?_)
    exact pad (E.refl j) (by decide)
  have b := eqDepth (w.map Fin.succ) p.succ x.succ 0
  have s := E.substitute _ (b.trans (by decide)) (atSlot x) (atSlot y) eqs
  rw [renEq,renEq] at s
  exact pad (ap s (ap (A.here.refl p x) v)) (by unfold J T; omega)

private theorem openChild {P : HF.Formula n} (a' : Pf Γ (childAt x b) J)
    (small : price P+64 ≤ K)
    (body : let Δ := andF (HF.Formula.mem 0 b.succ) (checkAt x.succ 0) ::
          Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Δ → Pf Δ (.mem 0 b.succ) 24 →
        Pf Δ (checkAt x.succ 0) 512 → Pf Δ (rename Fin.succ P) d) :
    Pf Γ P (max J d+48) := by
  let r := andF (HF.Formula.mem 0 b.succ) (checkAt x.succ 0)
  have v : price r ≤ K := by
    have h := childPrice x b
    rw [price,childAt,depth_ex] at h
    unfold r price; omega
  have h : Pf (r :: Γ.map (rename Fin.succ)) r 0 := get List.mem_cons_self
  exact a'.exE (body Atoms.Mem.bind (h.left v) (pad (h.right v) (by decide)))
    (childPrice x b) small

theorem carrySucc (i : Force.extend f Γ Δ) (s : Pf Γ (successor a b) d) :
    Pf Δ (successor (f a) (f b)) d := carry i s

private theorem splitLast (E : Order.EqEnv Γ) (A : Foundation.Data Γ w)
    (R : Realise Γ w) (U' : Unique Γ)
    (v : Pf Γ (valid w p) 512) (cy : Pf Γ (checkAt y a) 512)
    (s : Pf Γ (successor a b) 256) (m : Pf Γ (.mem c b) 24)
    (chk : Pf Γ (checkAt x c) 512) :
    Pf Γ (orF (child w p x y) (eqAt w p x y)) (J+8010) := by
  let D := N (child w p x y) :: Γ
  have i := addContext Γ (N (child w p x y))
  let l := HF.Formula.mem c a
  have t := comp i (addContext D l)
  have negative : Pf D (N l) (J+3) := by
    have n : Pf (l :: D) (N (child w p x y)) 0 := get (.tail _ List.mem_cons_self)
    have pos := R t p y a c x (carryValid t v) (carryCheck t cy) (get List.mem_cons_self)
      (carryCheck t chk)
    apply (ap n pos).impI.enlarge _ (by decide)
    simp only [l,price,depth,K]; omega
  have m' := ap (successorTest s c).1 m
  have z : Pf D (orF (.mem c a) (.eq c a)) 283 :=
    m'.weaken fun _ h => .tail _ h
  have ca : Pf D (.eq c a) (J+10) := pad (ap z negative) (by decide)
  have eq := checkedEqual (E.map i) (fun j => U' (comp i j)) (carryCheck i chk)
    (carryCheck i cy) ca
  have a' : Pf D (eqAt w p x y) (J+8000) := toForced (E.map i) (A.map i) (carryValid i v) eq
  apply a'.impI.enlarge _ (by omega)
  have r := Atoms.EqLogic.activeDepth w p x y
  have e := eqDepth w p x y
  simp only [child,price,depth,K]; omega

theorem step (E : Order.EqEnv Γ) (A : Foundation.Data Γ w) (C : Children Γ w)
    (R : Realise Γ w) (U' : Unique Γ)
    (cy : Pf Γ (checkAt y a) 512) (cz : Pf Γ (checkAt z b) 512)
    (s : Pf Γ (successor a b) 256) : Step Γ w y z where
  own p v := pad (R (sameContext Γ) p z b a y v cz (selfMember E s) cy) (by decide)
  incl p x v h := by
    have q := C (sameContext Γ) p y a x v cy h
    have sm : price (child w p x z)+64 ≤ K := by
      have := Atoms.EqLogic.activeDepth w p x z
      unfold price K child; omega
    apply pad (openChild (d:=J) q sm ?_) (by decide)
    intro Δ i m c
    exact R i p.succ z.succ b.succ 0 x.succ (carryValid i v) (carryCheck i cz)
      (oldMember (carrySucc i s) m) c
  split p x v h := by
    have q := C (sameContext Γ) p z b x v cz h
    have sm : price (orF (child w p x y) (eqAt w p x y))+64 ≤ K := by
      have := Atoms.EqLogic.activeDepth w p x y
      have e := eqDepth w p x y
      change price ((N (child w p x y)).imp (eqAt w p x y))+64 ≤ K
      simp only [child,price,depth,K]; omega
    apply pad (openChild (d:=J+8010) q sm ?_) (by decide)
    intro Δ i m c
    rw [orF,rename,renEq]
    exact splitLast (E.map i) (A.map i) (fun j => R (comp i j)) (fun j => U' (comp i j))
      (carryValid i v) (carryCheck i cy) (carrySucc i s) m c

theorem extension (E : Order.EqEnv Γ) (A : Foundation.Data Γ w) (C : Children Γ w)
    (R : Realise Γ w) (U' : Unique Γ)
    (cy : Pf Γ (checkAt y a) 512) (cz : Pf Γ (checkAt z b) 512)
    (s : Pf Γ (successor a b) 256) : Extension Γ w y z := by
  intro m Δ f i
  exact step (E.map i) (A.map i) (fun j => C (comp i j)) (fun j => R (comp i j))
    (fun j => U' (comp i j)) (carryCheck i cy) (carryCheck i cz) (carrySucc i s)

end Q5Bounds.Frontend.SetProof.Decide
end
