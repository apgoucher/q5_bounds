import Q5Bounds.Q5.Lower.Frontend.CodePermutationBlock
import Q5Bounds.Q5.Lower.Frontend.CodePermutationLabel

/-! # Functionality of the full name graph from the condition graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

private abbrev success (G T x y : Fin n) :=
  ex (ex (ex (ex (nameMatch (up4 G) (up4 T) (up4 x) (up4 y) 3 2 1 0))))

private abbrev isPair (v : Fin n) := ex (ex (ordered 1 0 v.succ.succ))

theorem depNameMatch (G T x y u p a b : Fin n) :
    depth (nameMatch G T x y u p a b) = 47 := by
  simp only [nameMatch,depth_and,orderedDepth,entryDepth,labelDepth]; rfl

private theorem depSuccess (G T x y : Fin n) : depth (success G T x y) = 59 := by
  simp only [success,depth_ex,depNameMatch]

private theorem seenPair (h : Pf Γ (success G T x y) 0) :
    Pf Γ (isPair x) 1024 := by
  refine pad (openFour h (by rw [depNameMatch]; decide)
    (Q:=isPair x) (of_decide_eq_true rfl) (e:=48) ?_) (by decide)
  intro Δ i p
  have k : price (nameMatch (up4 G) (up4 T) (up4 x) (up4 y) 3 2 1 0) ≤ K := by
    rw [price,depNameMatch]; decide
  unfold isPair
  rw [Line.rename_ex]
  apply Deriv.exI 3 (d:=36) _ (by rw [price,depth_ex,depth_rename,depth_ex,orderedDepth];decide)
  rw [Line.rename_ex,Line.rename_ex]
  apply Deriv.exI 2 (d:=24) _ (by rw [price,depth_ex,depth_rename,depth_rename,orderedDepth];decide)
  exact p.left k

open Order.Compose (Hit)
private theorem agree {u' a' b' p' : Fin n} (E : EqEnv Γ) (ext : Ext Γ)
    (D : Determines Γ .name T) (L : Pf Γ (layer 4 G x) 1024)
    (l : Pf Γ (nameMatch G T x y u p a b) 0)
    (r : Pf Γ (nameMatch G T x z u' p' a' b') 0) :
    Pf Γ (.eq y z) (2^201+60000) := by
  have hl := Hit.mk l ((depNameMatch ..).le.trans (by decide))
  have hr := Hit.mk r ((depNameMatch ..).le.trans (by decide))
  obtain ⟨uu,pp⟩ := pairInj E hl.left.pf hr.left.pf
  have k := (descendParts (a:=2) (d:=0) (by decide) E L (pad hl.left.pf (by decide))).1
  have aa := matchEntry (G:=G) (x:=u) (x':=u') (y:=a) (z:=a') E
    (pad (takeUnique (i:=1) (by decide) k) (by decide))
    (pad hl.right.right.left.pf (by decide))
    (pad hr.right.right.left.pf (by decide)) (pad uu (by decide))
  have nb : Pf Γ (label T p b') (max (max 24 24+512+5) 72+12200) :=
    changeFirst E (label (1 : Fin 3) 0 2) (by rw [labelDepth];decide) (two T b')
      (E.symm pp) hr.right.right.right.pf
  let A := label T p b
  let B := label T p b'
  have j := comp (plusHyp Γ A) (plusHyp (A::Γ) B)
  have la : Pf Γ A 72 := hl.right.right.right.pf
  have bb := cite (Q:=.eq b b') la (by unfold A;rw [labelDepth]; decide) (of_decide_eq_true rfl)
    (cite (Q:=.eq b b') (extra A nb) (by rw [labelDepth]; decide) (of_decide_eq_true rfl)
      (labels (x:=p) (E.map j) (ext.map j) (D.map j)
        (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)))
  exact pad (pairsEq E ext (pad hl.right.left.pf (by decide))
    (pad hr.right.left.pf (by decide)) (pad aa (by decide)) bb) (by decide)

theorem nameDeterminate (E : EqEnv Γ) (ext : Ext Γ) (D : Determines Γ .name T) :
    Determinate Γ .name G T := by
  intro m Δ f i x y z L l r
  let P := success (f G) (f T) x y
  let Q := success (f G) (f T) x z
  refine pad (branch (E.map i) (P:=P) (Q:=Q) (R:=isPair x) (x:=x) (d:=2^201+61000)
    ((depSuccess ..).le.trans (by decide)) ((depSuccess ..).le.trans (by decide))
    (of_decide_eq_true rfl) l r
    (seenPair (G:=f G) (T:=f T) (y:=y) (get List.mem_cons_self))
    (seenPair (G:=f G) (T:=f T) (y:=z) (get List.mem_cons_self)) ?_) (by decide)
  let Θ := Q :: P :: Δ
  have j := comp (plusHyp Δ P) (plusHyp (P :: Δ) Q)
  have a : Pf Θ P 0 := get (.tail _ List.mem_cons_self)
  have b : Pf Θ Q 0 := get List.mem_cons_self
  refine pad (openFour (Q:=.eq y z) a (e:=2^201+60300) (by rw [depNameMatch]; decide)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ k left
  have b' : Pf Ξ (success (up4 (f G)) (up4 (f T)) (up4 x) (up4 z)) 0 := carry k b
  refine pad (openFour (Q:=.eq (up4 y) (up4 z)) b' (e:=2^201+60000)
    (by rw [depNameMatch]; decide) (of_decide_eq_true rfl) ?_) (by decide)
  intro Λ u right
  have v := comp j (comp k u)
  have w := comp i v
  have s := carry v L
  rw [renLayer] at s
  exact agree (E.map w) (ext.map w) (D.map w) s
    (y:=up4 (up4 y)) (z:=up4 (up4 z))
    (u:=7) (p:=6) (a:=5) (b:=4) (u':=3) (p':=2) (a':=1) (b':=0) (carry u left) right

/-- Cut the already proved functionality of the condition graph into
the name argument. Its proof height enters only at the final cut. -/
theorem functionalName (E : EqEnv Γ) (ext : Ext Γ)
    (law : Order.closed n uniqueAx ∈ Γ) (h : Pf Γ (graph .name G M T) 0)
    (cond : Pf Γ (functional T) d) : Pf Γ (functional G) (max d (2^205) + 3) := by
  have i := plusHyp Γ (functional T)
  have localD : Determines (functional T :: Γ) .name T :=
    Determines.ofFunctional (get List.mem_cons_self)
  exact cite cond (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (functionalIf (E.map i) (ext.map i) (.tail _ law) (extra _ h)
      (nameDeterminate (E.map i) (ext.map i) localD))
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
