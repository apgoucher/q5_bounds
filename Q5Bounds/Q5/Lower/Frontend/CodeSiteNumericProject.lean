import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryNoReplace

/-! # Reading a proposed row at the singleton address

A table lookup can use an independent derivation of the three pairing
equations. Project their outputs, beginning at the two equal addresses.
This recovers the literal kind, program, numerical stack and answer.
No grammatical unambiguity assumption about the program is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf K pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open private Initial.project from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailRead
open private Row.Rejection.Probe.One.Counter.distinct
  from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryNoReplace
open private Search.Reflection.Operation.Forward.Joint.getEmpty
  Search.Reflection.Operation.Forward.Joint.insert
  from Q5Bounds.Q5.Lower.Frontend.CodeSearchPairAdjoin
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m k t d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {c a b h r w x y z u v l i j S : Fin n} {Q : HF.Formula n}

structure Fields (Γ : List (HF.Formula n)) (h c a b u x y z : Fin n) (d : Nat) : Prop where
  kind : Pf Γ (.eq h u) d
  code : Pf Γ (.eq c x) d
  stack : Pf Γ (.eq a y) d
  value : Pf Γ (.eq b z) d

theorem Fields.map (s : Fields Γ h c a b u x y z d) (e : Force.extend f Γ Δ) :
    Fields Δ (f h) (f c) (f a) (f b) (f u) (f x) (f y) (f z) d :=
  ⟨carry e s.kind, carry e s.code, carry e s.stack, carry e s.value⟩

theorem project (A : Base Γ) (eq : Pf Γ (.eq i j) d)
    (p : Address Γ k i c a b h r w) (q : Address Γ t j x y z u v l) :
    Fields Γ h c a b u x y z (d+2^227) := by
  have mid := Initial.project A eq p.outer q.outer r v (.inr ⟨rfl,rfl⟩)
  have tail := Initial.project A mid p.middle q.middle w l (.inr ⟨rfl,rfl⟩)
  exact ⟨pad (Initial.project A eq p.outer q.outer h u (.inl ⟨rfl,rfl⟩)) (by omega),
    pad (Initial.project A mid p.middle q.middle c x (.inl ⟨rfl,rfl⟩)) (by omega),
    pad (Initial.project A tail p.inner q.inner a y (.inl ⟨rfl,rfl⟩)) (by omega),
    pad (Initial.project A tail p.inner q.inner b z (.inr ⟨rfl,rfl⟩)) (by omega)⟩

/-- Project either child at an internal node of a program, without
assuming the output equality belongs to the smaller arithmetic calculus. -/
theorem projectPair (A : Base Γ) (eq : Pf Γ (.eq i j) d)
    (p : Pf Γ (pairF c a i) 0) (q : Pf Γ (pairF x y j) 0) :
    Pf Γ (.eq c x) (d+2^225) ∧ Pf Γ (.eq a y) (d+2^225) :=
  ⟨Initial.project A eq p q c x (.inl ⟨rfl,rfl⟩),
    Initial.project A eq p q a y (.inr ⟨rfl,rfl⟩)⟩

theorem distinct (A : Base Γ) (hk : k ≤ 31) (ht : t ≤ 31) (ne : t ≠ k)
    (p : Pf Γ (numeralF h k) 24) (q : Pf Γ (numeralF u t) 24)
    (eq : Pf Γ (.eq u h) d) : Pf Γ .bot (d+66000) := by
  let P := numeralF h k
  let Q := numeralF u t
  let R := HF.Formula.eq u h
  have i := Force.comp (Force.addContext Γ P) (Force.addContext _ Q)
  have j := Force.comp i (Force.addContext _ R)
  have no := Row.Rejection.Probe.One.Counter.distinct (k:=h) (y:=u) (A.map j)
    hk ht (Ne.symm ne) (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have out := no.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact pad (((out.inlineProof (extra Q (extra P eq))).inlineProof (extra P q)).inlineProof p)
    (by omega)

theorem readSingle (A : Base Γ) (row : SingleRow Γ S i)
    (addr : Address Γ k i c a b h r w) (hk : k ≤ 1) (ht : t ≤ 1)
    (E : Pf Γ (entryF t S x y z) 0) (sz : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → t = k → Pf Δ (.eq (f x) (f c)) (2^228) →
      Pf Δ (.eq (f y) (f a)) (2^228) → Pf Δ (.eq (f z) (f b)) (2^228) →
      Pf Δ (rename f Q) d) : Pf Γ Q (max d (2^229)+3000) := by
  refine pad (withEntry (d:=max d (2^229)) ht E sz ?_) (by omega)
  intro m Δ f j k' u v l _ hit target
  have eq := project (A.map j) ((row.map j).only hit) target (addr.map j)
  by_cases e : t = k
  · exact pad (go j e (pad eq.code (by decide)) (pad eq.stack (by decide))
      (pad eq.value (by decide))) (le_max_left ..)
  have bad := distinct (A.map j) (hk.trans (by decide)) (ht.trans (by decide)) e
    (addr.map j).label target.label eq.kind
  apply (extra ((rename f Q).imp .bot) bad).impI.classical.enlarge _ (by omega)
  simp only [price,K,depth,depth_rename]; omega

/-- Allocate the singleton for a new row from an empty member of the
inductive seed. Its validity as a table is not needed. -/
theorem withSingle (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ) (i : Fin n)
    (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ S, SingleRow Δ S (f i) → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^226) := by
  have q := Search.Reflection.Operation.Forward.Joint.getEmpty
    (A.closed _ List.mem_cons_self)
  have zero := q.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  let H := empty (0 : Fin (n+1))
  let Δ := H :: Γ.map (rename Fin.succ)
  let P := insertAt (0 : Fin (n+1)).succ i.succ.succ 0
  have e := Strong.bind Γ H
  have e' := Strong.bind Δ P
  have add := Search.Reflection.Operation.Forward.Joint.insert
    (DecoderArithmetic.Values.closedMap e paid) 0 i.succ
  have a := add.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  have h : Pf Δ H 0 := get List.mem_cons_self
  have out : Pf (P :: Δ.map (rename Fin.succ)) (rename Fin.succ (rename Fin.succ Q)) d := by
    rw [Line.rename_comp]
    exact go (Force.comp e e') 0 ⟨(0 : Fin (n+1)).succ, carry e' h, get List.mem_cons_self⟩
  have t := a.exE (q:=rename Fin.succ Q) out (of_decide_eq_true rfl)
    (by simp only [price,K,depth_rename]; omega)
  exact pad (zero.exE t (of_decide_eq_true rfl) (by simp only [price,K]; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
