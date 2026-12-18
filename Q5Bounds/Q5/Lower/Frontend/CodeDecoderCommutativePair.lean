import Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeRow

/-! # Recovering numerical bounds from an internal pairing witness

Both branches give inequalities on both coordinates with respect to the
code. The same context supplies the transitivity needed to compose bounds.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

open Unpair (lower upper lowerDepth upperDepth)
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext

private theorem strictChain (A : Data Γ) (J : Difference.Ind Γ)
    (nt : Pf Γ (number t) 512) (nz : Pf Γ (number z) 512)
    (l : Pf Γ (before x t) (2^221)) (r : Pf Γ (.mem t z) 0) :
    Pf Γ (before x z) (2^221+24) := by
  let p := HF.Formula.mem x t
  let q := HF.Formula.eq x t
  have k := Force.addContext Γ p
  have a := Difference.trans (x:=x) (A.map k) (closedMap k J) (extra p nt)
    (extra p nz) (get List.mem_cons_self) (extra p (pad r (by decide)))
  have E := A.basis.env.push q
  have e : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have b := ap (E.mem (E.symm e) (E.refl z)) (extra q r)
  exact splitAt l (left (q:=.eq x z) a (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (left (q:=.eq x z) b (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem chain (A : Data Γ) (J : Difference.Ind Γ)
    (nt : Pf Γ (number t) 512) (nz : Pf Γ (number z) 512)
    (l : Pf Γ (before x t) (2^221)) (r : Pf Γ (before t z) (2^221)) :
    Pf Γ (before x z) (2^222) := by
  let p := HF.Formula.mem t z
  let q := HF.Formula.eq t z
  have k := Force.addContext Γ p
  have a := strictChain (A.map k) (closedMap k J) (extra p nt) (extra p nz)
    (extra p l) (get List.mem_cons_self)
  have e : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have b := transfer (A.basis.env.push q) (extra q l) e
  exact pad (splitAt r a b (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

def bounds (x y z : Fin n) := andF (before x z) (before y z)

private theorem lowerBounds (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (m : Pf Γ (prodF y y t) 24) (p : Pf Γ (plus t x z) 48) :
    Pf Γ (bounds x y z) (2^222+24) := by
  have a := secondSum F.data F.compare F.left F.addInd F.ind F.difference p
  have b := firstSum F.data F.compare F.difference p
  have c := square F.data F.compare F.left F.addInd F.ind F.difference ny (pad m (by decide))
  have r := chain F.data F.difference (mulNumber m) (pad (plusNumber p) (by decide))
    c (pad b (by decide))
  exact a.andI r (of_decide_eq_true rfl)

private theorem upperBounds (F : Facts Γ) (p : Pf Γ (plus t x u) 48)
    (q : Pf Γ (plus u y z) 48) : Pf Γ (bounds x y z) (2^222+24) := by
  have a := secondSum F.data F.compare F.left F.addInd F.ind F.difference p
  have b := secondSum F.data F.compare F.left F.addInd F.ind F.difference q
  have c := firstSum F.data F.compare F.difference q
  have l := chain F.data F.difference (pad (plusNumber p) (by decide))
    (pad (plusNumber q) (by decide)) (pad a (by decide)) (pad c (by decide))
  exact l.andI b (of_decide_eq_true rfl)

private theorem lowerAt (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (lower x y z) 0) : Pf Γ (bounds x y z) (2^222+72) := by
  let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
  have r : price (lower x y z) ≤ K := by rw [price,lowerDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  have a : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have b := bind Γ p
  have w := fit (d.trans (by decide))
  have v := lowerBounds (t:=0) (x:=x.succ) (z:=z.succ) (F.map b) (num b ny) (a.left w)
    (pad (a.right w) (by decide))
  exact (h.right r).exE (p:=p) (q:=bounds x y z) v
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)

private theorem upperAt (F : Facts Γ) (h : Pf Γ (upper x y z) 0) :
    Pf Γ (bounds x y z) (2^222+120) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (upper x y z) ≤ K := by rw [price,upperDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  have a : Pf (Unpair.twoOpen Γ p) p 0 := get List.mem_cons_self
  have rp := fit (d.trans (by decide))
  have rq : price q ≤ K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
  have v := upperBounds (t:=1) (u:=0) (x:=x.succ.succ) (y:=y.succ.succ) (z:=z.succ.succ)
    (F.map (Unpair.underTwo Γ p)) ((a.right rp).left rq) ((a.right rp).right rq)
  have b : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have l := b.exE (q:=bounds x.succ y.succ z.succ) v
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)
  exact (h.right r).exE (p:=ex p) (q:=bounds x y z) l
    (room (by rw [depth_ex,depth_ex]; omega)) (of_decide_eq_true rfl)

theorem pairBounds (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (p : Pf Γ (pairF x y z) 48) : Pf Γ (bounds x y z) (2^222+144) := by
  let l := lower x y z
  let u := upper x y z
  have a := lowerAt (x:=x) (z:=z) (F.map (Force.addContext Γ l))
    (extra l ny) (get List.mem_cons_self)
  have b := upperAt (x:=x) (y:=y) (z:=z) (F.map (Force.addContext Γ u)) (get List.mem_cons_self)
  have h : Pf Γ (orF l u) 48 := p
  exact splitAt h a b (by rw [lowerDepth];decide) (by rw [upperDepth];decide)
    (of_decide_eq_true rfl)

theorem pair (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (p : Pf Γ (pairF x y z) 48) :
    Pf Γ (before x z) (2^223) ∧ Pf Γ (before y z) (2^223) := by
  have a := pairBounds F ny p
  exact ⟨pad (a.left (of_decide_eq_true rfl)) (by decide),
    pad (a.right (of_decide_eq_true rfl)) (by decide)⟩

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
