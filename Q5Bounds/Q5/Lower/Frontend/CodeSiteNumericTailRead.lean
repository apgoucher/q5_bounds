import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTail
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressCong
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagNumerals

/-! # Decoding a singleton answer at an arbitrary stack tail

All projection arguments refer to the unique address in W. Its leading
tag excludes every formula. A term at that address has program zero
and its result is the first component of the encoded assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf K pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open private Line.rename_pair Line.rename_num Line.rename_plus Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W w z a y i r t U x b p h l u v : Fin n}
  {P Q : HF.Formula n}

/-- The properties of the singleton needed to verify each law. -/
def Seed (Γ : List (HF.Formula n)) (W : Fin n) : Prop :=
  Base Γ ∧ ∃ U, Row.MP.Context Γ U ∧ ∃ z w a y i r t,
    AddSeed.Pf Γ (number z) 0 ∧ AddSeed.Pf Γ (numeralF z 0) 0 ∧
    AddSeed.Pf Γ (pairF w a y) 0 ∧ Address Γ 0 i z y w z r t ∧ SingleRow Γ W i

theorem Seed.map (B : Seed Γ W) (e : Force.extend g Γ Δ) : Seed Δ (g W) := by
  obtain ⟨A,U,C,z,w,a,y,i,r,t,nz,zero,st,addr,row⟩ := B
  have moved := DecoderArithmetic.Values.carry e st
  rw [Line.rename_pair] at moved
  exact ⟨A.map e,g U,C.map e,g z,g w,g a,g y,g i,g r,g t,DecoderArithmetic.Values.num e nz,
    Index.liftNum e zero,moved,addr.map e,row.map e⟩

private theorem project {f : Nat} (A : Base Γ) (eq : Pf Γ (.eq y t) d)
    (p : Pf Γ (pairF w a y) e) (q : Pf Γ (pairF z b t) f)
    (i j : Fin n) (side : (i = w ∧ j = z) ∨ (i = a ∧ j = b)) :
    Pf Γ (.eq i j) (d+e+f+2^225) := by
  let P := pairF w a y
  let Q := pairF z b t
  let R := HF.Formula.eq y t
  have m := Force.comp (Force.addContext Γ P) (Force.addContext _ Q)
  have h := Force.comp m (Force.addContext _ R)
  have r := Row.MP.Witness.Reach.Pure.pairProject (x:=w) (y:=a) (z:=y)
    (i:=z) (j:=b) (w:=t) (d:=0) (A.map h)
    (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) i j side
  have r' := r.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact pad (((r'.inlineProof (extra Q (extra P eq))).inlineProof (extra P q)).inlineProof p)
    (by omega)

theorem Seed.noFormula (B : Seed Γ W) (E : Pf Γ (entryF 1 W p x b) 0) :
    Pf Γ .bot (2^229) := by
  obtain ⟨A,U,C,z,w,a,y,i,r,t,nz,zero,st,addr,row⟩ := B
  refine pad (withEntry (Q:=.bot) (d:=2^227) (by decide) E (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e j h u v _ hit target
  have eq := (row.map e).only hit
  have label := project (A.map e) eq target.outer (addr.map e).outer h (f z) (.inl ⟨rfl,rfl⟩)
  exact pad (Row.MP.Tag.conflict (C.map e) (by decide) (by decide) (by decide)
    label target.label (addr.map e).label) (by decide)

private theorem readTerm (A : Base Γ) (row : SingleRow Γ W i)
    (addr : Address Γ 0 i z y w z r t) (E : Pf Γ (entryF 0 W p x b) 0)
    (sm : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → Pf Δ (.eq (g p) (g z)) (2^227) →
      Pf Δ (.eq (g x) (g y)) (2^227) → Pf Δ (.eq (g b) (g w)) (2^227) →
      Pf Δ (rename g Q) (2^228)) :
    Pf Γ Q (2^229) := by
  refine pad (withEntry (d:=2^228) (by decide) E sm ?_) (by decide)
  intro m Δ f e j h u v _ hit target
  have ref := addr.map e
  have eq := (row.map e).only hit
  have mid := project (A.map e) eq target.outer ref.outer u (f r) (.inr ⟨rfl,rfl⟩)
  have tail := project (A.map e) mid target.middle ref.middle v (f t) (.inr ⟨rfl,rfl⟩)
  refine go e ?_ ?_ ?_
  · exact pad (project (A.map e) mid target.middle ref.middle (f p) (f z) (.inl ⟨rfl,rfl⟩)) (by decide)
  · exact pad (project (A.map e) tail target.inner ref.inner (f x) (f y) (.inl ⟨rfl,rfl⟩)) (by decide)
  · exact pad (project (A.map e) tail target.inner ref.inner (f b) (f w) (.inr ⟨rfl,rfl⟩)) (by decide)

theorem Seed.head (B : Seed Γ W) (stack : Pf Γ (pairF l u x) 0)
    (E : Pf Γ (entryF 0 W p x b) 0) : Pf Γ (.eq b l) (2^229) := by
  obtain ⟨A,U,C,z,w,a,y,i,r,t,nz,zero,st,addr,row⟩ := B
  refine readTerm A row addr E (of_decide_eq_true rfl) ?_
  intro m Δ f e _ eq out
  have p₁ := carry e stack
  have p₂ := DecoderArithmetic.Values.carry e st
  rw [Line.rename_pair] at p₁ p₂
  have key := project (A.map e) eq p₁ (p₂.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    (f l) (f w) (.inl ⟨rfl,rfl⟩)
  exact pad (Order.AtRank.trans (by decide) (A.map e).eq out
    (Order.AtRank.symm (by decide) (A.map e).eq key)) (by decide)

theorem Seed.noFunction (B : Seed Γ W) (tag : Pf Γ (numeralF h 2) 0)
    (node : Pf Γ (pairF h u p) 0) (E : Pf Γ (entryF 0 W p x b) 0) :
    Pf Γ .bot (2^229) := by
  obtain ⟨A,U,C,z,w,a,y,i,r,t,nz,zero,st,addr,row⟩ := B
  refine readTerm A row addr E (of_decide_eq_true rfl) ?_
  intro m Δ f e eq _ _
  have graph := carry e node
  rw [Line.rename_pair] at graph
  have p₀ := Tag.Scheme.zeroPair (A.map e) (DecoderArithmetic.Values.num e nz) (Index.liftNum e zero)
  have key := project (A.map e) eq graph p₀ (f h) (f z) (.inl ⟨rfl,rfl⟩)
  exact pad (Row.MP.Tag.conflict (C.map e) (by decide) (by decide) (by decide)
    key (Row.MP.Tag.mapLit e (pad tag (by decide))) (addr.map e).label) (by decide)

theorem Seed.noTail (B : Seed Γ W) (one : Pf Γ (numeralF l 1) 0)
    (sum : Pf Γ (plus v l u) 0) (node : Pf Γ (pairF h u p) 0)
    (E : Pf Γ (entryF 0 W p x b) 0) : Pf Γ .bot (2^229) := by
  obtain ⟨A,U,C,z,w,a,y,i,r,t,nz,zero,st,addr,row⟩ := B
  refine readTerm A row addr E (of_decide_eq_true rfl) ?_
  intro m Δ f e eq _ _
  have graph := carry e node
  rw [Line.rename_pair] at graph
  have p₀ := Tag.Scheme.zeroPair (A.map e) (DecoderArithmetic.Values.num e nz) (Index.liftNum e zero)
  have key := project (A.map e) eq graph p₀ (f u) (f z) (.inr ⟨rfl,rfl⟩)
  have lit := Row.MP.Tag.mapLit e one
  have size := Row.Recognize.numeralSize (i:=1) (by decide) (f l)
  rw [numeralF] at lit size
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=2^227+2^226)
    lit (size.trans (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j _ succ
  have k := Force.comp e j
  have D := A.map k
  have pos := AddAdvance.selfMember D.facts.data.basis.env (a:=0) (b:=(f l).succ)
    succ.arithmetic
  have add := carry k sum
  rw [Line.rename_plus] at add
  have lt := Row.MP.Strict.positive D.facts pos add.arithmetic
  have inc := Order.AtRank.mem (k:=K) (by decide) D.eq
    (Order.AtRank.refl (by decide) D.eq (f v).succ) (carry j key)
  have small := ap inc (lt.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
  have vac := Index.liftNum k zero
  rw [numeralF] at vac
  have no : Pf Θ ((HF.Formula.mem (f v).succ (f z).succ).imp .bot) 2 :=
    (vac.allE (f v).succ).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap no small) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
end
