import Q5Bounds.Q5.Lower.Frontend.CodeTransposeBase
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinExists
import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs

/-! # Inserting the next row of a partial offset table

Choose an ordered pair code p for (i,j), then form D = ⋃{G,{p}}.
Every old graph entry uses its original pair code in D. Conversely,
an entry of D has a code t which either belongs to G or equals p.
In the latter case equality of the two codes determines both coordinates.
No assertion of functionality or totality is needed for this construction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done)
open Atoms.Equation (Unions comparePairs)
open Decide
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {G D i j x y t : Fin n}

/-- Both the ordered pair and its insertion are asserted at the two
new slots, so the access rules persist under every context extension. -/
structure Inserted (Γ : List (HF.Formula n)) (G i j D : Fin n) : Prop where
  eq : EqEnv Γ
  code : ∃ p, Pf Γ (ordered i j p) 0 ∧ Pf Γ (Graph.adjoin G p D) 0

theorem Inserted.map (a : Inserted Γ G i j D) (h : Force.extend f Γ Δ) :
    Inserted Δ (f G) (f i) (f j) (f D) := by
  obtain ⟨p,k,g⟩ := a.code
  exact ⟨a.eq.map h,f p,carry h k,Graph.mapAdjoin h g⟩

theorem Inserted.old (a : Inserted Γ G i j D) (h : Pf Γ (entry G x y) d) :
    Pf Γ (entry D x y) (d+160) := by
  obtain ⟨_,_,g⟩ := a.code
  exact pad (Graph.entryMono (Graph.subsetOfAdjoin g) h) (by omega)

theorem Inserted.fresh (a : Inserted Γ G i j D) :
    Pf Γ (entry D i j) 63 := by
  obtain ⟨_,k,g⟩ := a.code
  exact Graph.adjoinEntry a.eq g k

private theorem altSize (G i j x y : Fin n) :
    depth (orF (entry G x y) (andF (.eq x i) (.eq y j))) ≤ 430 := by
  rw [Switch.orDepth,depth_and]
  have := Graph.entDepth G x y
  simp only [depth]
  omega

private theorem Inserted.atCode (a : Inserted Γ G i j D)
    (s : Pf Γ (ordered x y t) 24) (m : Pf Γ (.mem t D) 24) :
    Pf Γ (orF (entry G x y) (andF (.eq x i) (.eq y j))) 1600 := by
  obtain ⟨p,k,g⟩ := a.code
  have split := (Graph.atAdjoin g t).left.ap m
  let P := HF.Formula.mem t G
  let Q := HF.Formula.eq t p
  have v : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have w : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have l := Switch.left (Graph.entryIntro (extra P s) v) (altSize G i j x y)
  have E := a.eq.push Q
  obtain ⟨a₁,a₂⟩ := comparePairs E (pad (extra Q s) (by decide))
    (pad (extra Q k) (by decide)) (E.symm w)
  have r := Switch.right (a₁.andI a₂ (of_decide_eq_true rfl)) (altSize G i j x y)
  exact pad (Graph.casesOr split (altSize G i j x y) l r) (by decide)

theorem Inserted.invert (a : Inserted Γ G i j D) (h : Pf Γ (entry D x y) 0) :
    Pf Γ (orF (entry G x y) (andF (.eq x i) (.eq y j))) 1800 := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 D.succ)
  have f := Order.added P Γ
  have e := Hit.mk h ((Graph.entDepth ..).trans (by decide))
  have b := (a.map f).atCode (x:=x.succ) (y:=y.succ) (t:=0)
    e.opened.left.pf e.opened.right.pf
  exact pad (e.elim (p:=orF (entry G x y) (andF (.eq x i) (.eq y j)))
    (e:=1600) (done b) (altSize ..)) (by decide)

/-- Use a fresh graph without introducing an extra Separation instance. -/
theorem insert (E : EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (union : Unions Γ)
    (G i j : Fin n) {P : HF.Formula n} (small : depth P ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ D, Inserted Δ (f G) (f i) (f j) D → Pf Δ (rename f P) d) :
    Pf Γ P (d+1000) := by
  let p := ordered i.succ j.succ 0
  let Δ := p :: Γ.map (rename Fin.succ)
  let q := Graph.adjoin G.succ.succ 1 0
  have f := Order.added p Γ
  have h := Order.added q Δ
  have s : Pf Δ p 0 := get List.mem_cons_self
  have a := Graph.adjoinExists (E.map f) (f _ pair) (union.map f) G.succ 0
  have ins : Inserted (q :: Δ.map (rename Fin.succ)) G.succ.succ i.succ.succ j.succ.succ 0 :=
    ⟨E.map (comp f h),1,carry h s,get List.mem_cons_self⟩
  have step := use (comp f h) 0 ins
  have next := a.exE (q:=rename Fin.succ P) (p:=q) (e:=d)
    (by rw [Line.rename_comp]; exact step) (of_decide_eq_true rfl)
    (Order.room ((depth_rename _ _).le.trans small))
  have sm : depth (Order.pairs i j) ≤ 430 := by
    rw [Order.pairs,depth_ex]
    have := Graph.ordDepth i.succ j.succ 0
    omega
  exact pad ((Order.makePairs pair i j).exE (q:=P) (p:=p) next
    (Order.room sm) (Order.room small)) (by omega)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
