import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartialStep
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmpty

/-! # A single table for every member of an internal bound

Use inclusion in the final bound as the premise of the induction
predicate. At a successor this inclusion yields both the inclusion
for the predecessor and the right to request one further table. No
choice of witnesses for an externally indexed sequence is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra fit room)
open Row.Rejection.Trail (Fits done)
open Rest (child childSize childrenSize childMap)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W y a i j b u r A B C : Fin n} {Q : HF.Formula n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {many : Bool}

open Source.Forcing.Decoder (four)
open private Strong.Cut Strong.Cut.mk Strong.Cut.finish from Q5Bounds.Q5.Lower.Frontend.CodeStrongBase

attribute [local irreducible] combined Rest.rest

def below (i u : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ) (.mem 0 u.succ))

def test : HF.Formula 5 := (below 0 3).imp (packet true 1 2 0 4)

theorem testSize : depth test ≤ 354 := by
  have h := packetSize true (1 : Fin 5) 2 0 4
  rw [test,depth]
  have b : depth (below (0 : Fin 5) 3) = 2 := rfl
  omega

theorem testAt (σ : Fin 4 → Fin n) (i : Fin n) :
    Strong.test test σ i = (below i (σ 2)).imp (packet true (σ 0) (σ 1) i (σ 3)) := by
  rw [Strong.test,test,rename,packetMap]
  rfl

/-- Each individual child can arrive with a different accepted table. -/
def Each (Γ : List (HF.Formula n)) (y a u b : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i, AddSeed.Pf Δ (number i) 0 → AddSeed.Pf Δ (.mem i (f u)) 0 →
      Pf Δ (packet false (f y) (f a) i (f b)) d

theorem Each.map (h : Each Γ y a u b d) (e : Force.extend g Γ Δ) :
    Each Δ (g y) (g a) (g u) (g b) d := fun j => h (Force.comp e j)

private theorem base (ez : Pf Γ (empty i) 24) (ni : Pf Γ (number i) 512) (y a b : Fin n) :
    Pf Γ (packet true y a i b) 40100 := by
  let N := number (0 : Fin (n+1))
  let H := HF.Formula.mem (0 : Fin (n+1)) i.succ
  let P := child i.succ y.succ a.succ 0 b.succ
  have no : Pf (Γ.map (rename Fin.succ)) (H.imp .bot) 26 :=
    ez.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have bad := ap (extra H (extra N no)) (get (d:=0) List.mem_cons_self)
  have t : Pf Γ (Rest.children true i y a i b) 100 := by
    apply (extra (P.imp .bot) bad).impI.classical.impI.impI.allI.enlarge _ (by decide)
    have sm : depth P ≤ 196 := childSize ..
    have nm : depth N = 19 := rfl
    simp only [K,price,depth,H]
    omega
  exact pad (pack (many:=true) (y:=y) (a:=a) (i:=i) (b:=b)
    (pad (finiteEmpty ni) (by decide)) (acceptEmpty ez) t) (by decide)

private theorem restrict (suc : AddSeed.Pf Γ (successor i j) 24) (h : Pf Γ (below j u) 0) :
    Pf Γ (below i u) 400 := by
  let H := HF.Formula.mem (0 : Fin (n+1)) i.succ
  have e := Strong.bind Γ H
  have sc := DecoderArithmetic.Values.succMap e suc
  have inc := (AddAdvance.successorTest (AddSeed.pad sc (by decide)) 0).2
  have z : Pf (H::Γ.map (rename Fin.succ)) H 0 := get List.mem_cons_self
  have l : Pf (H::Γ.map (rename Fin.succ)) (orF H (.eq 0 i.succ)) 13 :=
    (Fits.left _ (done z)) (of_decide_eq_true rfl)
  have t : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 j.succ) (.mem 0 u.succ)) 2 :=
    h.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have f := ap (extra H t) (ap (inc.enlarge (show AddSeed.K ≤ K by decide) le_rfl) l)
  exact f.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem step (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (childAt : Each Γ y a u b d) (suc : Pf Γ (successor i j) 24)
    (ni : Pf Γ (number i) 512)
    (prev : Pf Γ ((below i u).imp (packet true y a i b)) 51) :
    Pf Γ ((below j u).imp (packet true y a j b)) (max d (2^225)+10000) := by
  let H := below j u
  let S := successor i j
  let N := number i
  let M := HF.Formula.mem i u
  have ext := Force.comp (Force.addContext Γ H) (Force.addContext _ S)
  have old := h.map ext
  have low : Pf (S::H::Γ) H 0 := get (.tail _ List.mem_cons_self)
  have sc : AddSeed.Pf (S::H::Γ) S 24 := AddSeed.get List.mem_cons_self
  have seat := AddAdvance.selfMember old.basis.facts.data.basis.env (AddSeed.pad sc (by decide))
  have eq : Pf (S::H::Γ) ((HF.Formula.mem i j).imp M) 2 :=
    (low.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have lt := ap eq (seat.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
  have cover := Force.comp ext (Force.comp (Force.addContext _ N) (Force.addContext _ M))
  have add : Pf (M::N::S::H::Γ) (packet false y a i b) d :=
    childAt cover i (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have out := (add.inlineProof (extra N lt)).inlineProof (extra S (extra H ni))
  have init := ap (extra S (extra H prev)) (restrict sc low)
  have t := (append old paid sc init out).inlineProof (extra H suc)
  apply t.impI.enlarge _ (by omega)
  exact max_le le_rfl (fit (by
    have p := packetSize true y a j b
    have r : depth H = 2 := rfl
    rw [depth]
    omega))

theorem casesOfEach (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (childAt : Each Γ y a u b d) :
    Strong.Cases Γ test (four y a u b) (max d (2^225)+10000) := by
  refine ⟨testSize.trans (by decide),?_,?_⟩
  · intro m Δ f e i z ni
    rw [testAt]
    let H := below i (f u)
    have h := extra H (base z ni (f y) (f a) (f b))
    apply h.impI.enlarge _ (by omega)
    have t := packetSize true (f y) (f a) i (f b)
    have r : depth H = 2 := rfl
    exact max_le le_rfl (fit (by rw [depth]; omega))
  intro m Δ f e i j sc ni nj ih
  rw [testAt] at ih ⊢
  exact step (h.map e) paid (childAt.map e) sc ni ih

/-- The caller supplies the subset defined by `test` on the actual number domain. -/
theorem full (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (domain : Strong.Domain Γ A)
    (subset : Pf Γ (Strong.subset test A (four y a u b)) e)
    (nu : Pf Γ (number u) 512) (childAt : Each Γ y a u b d) :
    Pf Γ (packet true y a u b) (max e (max d (2^225))+11000) := by
  let σ := four y a u b
  let t := Strong.law test A.succ 0 (Fin.succ ∘ σ)
  let Θ := t :: Γ.map (rename Fin.succ)
  have c := casesOfEach h paid childAt
  have cut : Strong.Cut Θ test A.succ 0 (Fin.succ ∘ σ) (max d (2^225)+10000) :=
    Strong.Cut.mk (get List.mem_cons_self) (domain.next t) (c.map (Strong.bind Γ t))
  have atEnd : Pf Θ (rename Fin.succ (Strong.test test σ u)) (max d (2^225)+10000+600) := by
    rw [Strong.renameTest]
    exact Strong.Cut.finish cut (y:=u.succ) (Strong.raise t nu)
  have v := subset.exE (p:=t) (q:=Strong.test test σ u) atEnd
    (room ((Strong.subsetSize c.small A σ).trans (by decide)))
    (room (by rw [Strong.test,depth_rename];exact c.small.trans (by decide)))
  rw [testAt] at v
  have self : Pf Γ (below u u) 6 := by
    have r : Pf (.mem 0 u.succ::Γ.map (rename Fin.succ)) (.mem 0 u.succ) 0 :=
      get List.mem_cons_self
    exact r.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
  exact pad (ap v self) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
end
