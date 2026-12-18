import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanEntries
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap

/-! # A table containing exactly the numeric addresses of two input tables

Every number belongs to the inductive container supplied by the arithmetic
context. Separating the numbered entries of either input on this container
therefore needs one predicate, independently of the two input tables.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth depth_rename)
open Strong (Pf K get ap pad fit extra carry)
open SetArithmetic (rename)
open Source.Forcing.Decoder (four four_map)
open AddAdvance (induct)
open private Line.rename_comp Line.rename_and Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {g : Fin n → Fin m} {N A B C i : Fin n} {Q : HF.Formula n}
    {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

def unionTest : HF.Formula 5 := andF (number 0) (orF (.mem 0 1) (.mem 0 2))

theorem unionTestSize : depth unionTest ≤ 210 := by decide

structure Union (Γ : List (HF.Formula n)) (A B C : Fin n) : Prop where
  left : Included Γ A C 200
  right : Included Γ B C 200
  split : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i, AddSeed.Pf Δ (number i) 0 → Pf Δ (.mem i (f C)) 0 →
    Pf Δ (orF (.mem i (f A)) (.mem i (f B))) 200
  numeric : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i, Pf Δ (.mem i (f C)) 0 → Pf Δ (number i) 200

theorem Union.map (h : Union Γ A B C) (e : Force.extend g Γ Δ) : Union Δ (g A) (g B) (g C) :=
  ⟨h.left.map e,h.right.map e,fun j => h.split (Force.comp e j),
    fun j => h.numeric (Force.comp e j)⟩

private abbrev row (i N A B : Fin n) :=
  andF (.mem i N) (andF (number i) (orF (.mem i A) (.mem i B)))

private abbrev law (N A B C : Fin n) := Strong.law unionTest N C (four A B A B)

private theorem atAddress (w : Pf Γ (law N A B C) 0) (i : Fin n) :
    Pf Γ ((HF.Formula.mem i C).imp (row i N A B)) 26 ∧
    Pf Γ ((row i N A B).imp (.mem i C)) 26 := by
  let σ := four A B A B
  have small := unionTestSize.trans (by decide : 210 ≤ 1000)
  have b := Strong.rowSize small N.succ C.succ (Fin.succ ∘ σ) 0
  have u := (w.allE i).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row unionTest N.succ C.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth];omega))) le_rfl
  rw [Strong.renameRow] at u
  have t : Pf Γ (Strong.row unionTest N C σ i) 2 := u
  have cost := fit ((Strong.rowSize small N C σ i).trans (by decide))
  have z := And.intro (t.left cost) (t.right cost)
  simp only [Strong.part,Strong.test,unionTest,Line.rename_and,Line.rename_number,
    Line.rename_or,rename] at z
  exact z

private theorem write (w : Pf Γ (law N A B C) 0) (s : Pf Γ (induct N) 0)
    (num : AddSeed.Pf Γ (number i) 0)
    (src : Pf Γ (orF (.mem i A) (.mem i B)) 16) : Pf Γ (.mem i C) 200 := by
  have t : Pf Γ (number i) 0 := num.enlarge (by decide) le_rfl
  have h : Pf Γ ((induct N).imp (.mem i N)) 2 :=
    (t.allE N).enlarge (of_decide_eq_true rfl) le_rfl
  have u := t.andI src (of_decide_eq_true rfl)
  exact pad (ap (atAddress w i).2 ((ap h s).andI u (of_decide_eq_true rfl))) (by decide)

private theorem read (w : Pf Γ (law N A B C) 0) (src : Pf Γ (.mem i C) 0) :
    Pf Γ (andF (number i) (orF (.mem i A) (.mem i B))) 51 :=
  (ap (atAddress w i).1 src).right (of_decide_eq_true rfl)

private theorem mapped (w : Pf Γ (law N A B C) 0) (e : Force.extend g Γ Δ) :
    Pf Δ (law (g N) (g A) (g B) (g C)) 0 := by
  have r := carry e w
  rw [law,Strong.renameLaw,four_map] at r
  exact r

private theorem atUnion (s : Pf Γ (induct N) 0) (w : Pf Γ (law N A B C) 0) :
    Union Γ A B C := by
  refine ⟨⟨?_⟩,⟨?_⟩,?_,?_⟩
  · intro m Δ f e i ni h
    apply write (mapped w e) (carry e s) ni
    let p := (HF.Formula.mem i (f A)).imp .bot
    have no : Pf (p::Δ) p 0 := get List.mem_cons_self
    have bad := extra ((HF.Formula.mem i (f B)).imp .bot) (ap no (extra p h))
    exact bad.impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · intro m Δ f e i ni h
    apply write (mapped w e) (carry e s) ni
    exact (extra ((HF.Formula.mem i (f A)).imp .bot) h).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  · intro m Δ f e i _ h
    exact pad ((read (mapped w e) h).right (of_decide_eq_true rfl)) (by decide)
  · intro m Δ f e i h
    exact pad ((read (mapped w e) h).left (of_decide_eq_true rfl)) (by decide)

/-- Allocate the table in the context where both input sets have been supplied. -/
theorem withUnion (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (A B : Fin n) (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C, Union Δ (f A) (f B) C → Pf Δ (rename f Q) d) : Pf Γ Q (d+200) := by
  let P := induct (0 : Fin (n+1))
  let Ξ := P :: Γ.map (rename Fin.succ)
  let σ := four A.succ B.succ A.succ B.succ
  let R := Strong.law unionTest (Fin.succ (0 : Fin (n+1))) 0 (Fin.succ ∘ σ)
  let Θ := R :: Ξ.map (rename Fin.succ)
  have e := Strong.bind Γ P
  have j := Strong.bind Ξ R
  have seed : Pf Γ (ex P) 0 := get (h.basis.closed _ List.mem_cons_self)
  have q : Pf Ξ P 0 := get List.mem_cons_self
  have small := unionTestSize.trans (by decide : 210 ≤ 1000)
  have t := Strong.separate ((h.map e).laws _ paid) small 0 σ
  have u : Pf Θ (law 1 A.succ.succ B.succ.succ 0) 0 := by
    unfold Θ R σ
    rw [four_map]
    exact get List.mem_cons_self
  have v := atUnion (Strong.raise R q) u
  have b : Pf Θ (rename Fin.succ (rename Fin.succ Q)) d := by
    rw [Line.rename_comp]
    exact go (Force.comp e j) 0 v
  have a := t.exE (p:=R) (q:=rename Fin.succ Q) b
    (Strong.room ((Strong.subsetSize small 0 σ).trans (by decide)))
    (by rw [price,depth_rename]; unfold K; omega)
  exact pad (seed.exE (q:=Q) a (of_decide_eq_true rfl)
    (by unfold K price; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
