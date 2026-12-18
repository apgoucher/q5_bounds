import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackMap
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssemble
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProject

/-! # Writing the grammar set at a numerical address

Both tests quantify over all decodings of an address. Cancel the three
pairs once, then use equality substitution in the whole clause. In
particular a term address owes no answer for a formula and vice versa.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.MP (sat satMap)
open Row.Rejection.Probe.Logic.Special.Alignment (withAddress)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {π : Fin 6 → Fin n} {ν H S : Fin n}

open Source.Forcing.Decoder (four four_map)
open HistoryAgreement.Graph (Ground)

namespace Proof.Scan.Truth
variable {U D A : Fin n} {R : HF.Formula 5}

variable {k' : Nat} {l v c : Fin n} {Q : HF.Formula n}

private def fill (x y z : Fin n) : Fin (n+3) → Fin n :=
  Fin.cases x (Fin.cases y (Fin.cases z id))

private theorem agree {v' : Fin m} (B : Base Δ)
    (p : Fields Δ (g h) (g x) (g y) (g z) v' (g a) (g b) (g c) d) (i : Fin (n+3)) :
    Pf Δ (.eq ((g ∘ fill x y z) i) ((g ∘ fill a b c) i)) (d+5) ∧
    Pf Δ (.eq ((g ∘ fill a b c) i) ((g ∘ fill x y z) i)) (d+5) := by
  have one {x y : Fin m} (t : Pf Δ (.eq x y) d) :
      Pf Δ (.eq x y) (d+5) ∧ Pf Δ (.eq y x) (d+5) :=
    ⟨pad t (by omega),Order.AtRank.symm (by decide) B.eq t⟩
  refine Fin.cases (one p.code) (Fin.cases (one p.stack) (Fin.cases (one p.value) ?_)) i
  intro j
  have r := Order.AtRank.refl (k:=K) (by decide) B.eq (g j)
  exact ⟨pad r (by omega),pad r (by omega)⟩

private theorem atAddress {P : HF.Formula (n+3)} {Q : HF.Formula n}
    (B : Base Γ) (addr : Address Γ k i x y z h r w) (hk : k ≤ 1) (hj : k' ≤ 1)
    (sz : depth P ≤ 1300)
    (eq : rename (fill a b c) P = (index k' i a b c).imp Q)
    (body : k' = k → Pf Γ (rename (fill x y z) P) d) :
    Pf Γ (rename (fill a b c) P) (max d (2^229)+300) := by
  let I := index k' i a b c
  have szq : depth (I.imp Q) ≤ 1300 := by rw [← eq,depth_rename]; exact sz
  have sq : depth Q ≤ 2000 := by rw [depth] at szq; omega
  have e := Force.addContext Γ I
  have t : Pf (I :: Γ) I 0 := get List.mem_cons_self
  rw [eq]
  apply Deriv.enlarge (Deriv.impI (p:=I) (k:=K) (d:=max d (2^229)+210) ?_)
    (max_le le_rfl (fit (szq.trans (by decide)))) (by omega)
  refine pad (withAddress (d:=max d (2^229)+10) t hj sq ?_) (by omega)
  intro m Δ f j u v l alt
  have E := Force.comp e j
  have A' := B.map E
  have src := addr.map E
  have fields := project A' (Order.AtRank.refl (by decide) A'.eq _) src alt

  by_cases same : k' = k
  · have flow := Order.AtRank.congr A'.eq P (k:=K) (d:=2+2^227+5) (by unfold K; omega)
      (f ∘ fill x y z) (f ∘ fill a b c) (agree (g:=f) (h:=h) A' fields) (by decide)
    rw [← Line.rename_comp,← Line.rename_comp,eq,rename] at flow
    exact pad (ap (ap flow (carry E (body same))) (carry j t)) (by omega)
  have no := distinct A' (hj.trans (by decide)) (hk.trans (by decide)) (Ne.symm same)
    alt.label src.label fields.kind
  apply (extra ((rename f Q).imp .bot) no).impI.classical.enlarge _ (by omega)
  simp only [price,K,depth,depth_rename]; omega

private theorem openEach {ρ : Fin m → Fin n} {u : Fin m} {p : HF.Formula (m+1)}
    (h : depth (each u p) ≤ 3000)
    (next : ∀ {l} {Δ : List (HF.Formula l)} {f : Fin n → Fin l}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (.mem v (f (ρ u))) 0 →
      Pf Δ (rename (Fin.cases v (f ∘ ρ)) p) d) :
    Pf Γ (rename ρ (each u p)) (d+6) := by
  have q := next (Strong.bind Γ (.mem 0 (ρ u).succ)) 0 (get List.mem_cons_self)
  have s : depth (rename ρ (each u p)) ≤ 3000 := by rw [depth_rename]; exact h
  rw [each,rename,rename,rename] at s ⊢
  exact q.impI.allI.enlarge (max_le (max_le le_rfl (fit (by simp only [depth] at s ⊢; omega)))
    (fit (s.trans (by decide)))) le_rfl

/-- Prove the instantiated clause for one address, leaving the heap
and all the numerical inputs to the clause open. -/
private theorem formulaCase (sg : depth good ≤ 1000)
    (B : Base Γ) (addr : Address Γ k i x y z h r w) (hk : k ≤ 1)
    (body : 1 = k → Pf Γ (clause good i H U T D x y z p σ v o) d) (a b c : Fin n) :
    Pf Γ (clause good i H U T D a b c p σ v o) (max d (2^229)+300) := by
  let f := shiftSlots n 3
  let P := clause good (f i) (f H) (f U) (f T) (f D) 0 1 2 (f p) (f σ) (f v) (f o)
  have same (a b c : Fin n) :
      rename (fill a b c) P = clause good i H U T D a b c p σ v o := by
    unfold P; rw [clauseMap]; rfl
  rw [← same]
  exact atAddress B addr hk (k':=1) le_rfl
    (show depth P ≤ 1300 from (clauseSize sg ..).trans (by decide)) (same a b c)
    (fun e => (same x y z).symm ▸ body e)

private theorem termCase (sg : depth good ≤ 1000)
    (B : Base Γ) (addr : Address Γ k i x y z h r w) (hk : k ≤ 1)
    (body : 0 = k → Pf Γ (termClause good i H U T D x y z σ v) d) (a b c : Fin n) :
    Pf Γ (termClause good i H U T D a b c σ v) (max d (2^229)+300) := by
  let f := shiftSlots n 3
  let P := termClause good (f i) (f H) (f U) (f T) (f D) 0 1 2 (f σ) (f v)
  have same (a b c : Fin n) :
      rename (fill a b c) P = termClause good i H U T D a b c σ v := by
    unfold P; rw [termClauseMap]; rfl
  rw [← same]
  exact atAddress B addr hk (k':=0) (by decide)
    (show depth P ≤ 1300 from (termClauseSize sg ..).trans (by decide)) (same a b c)
    (fun e => (same x y z).symm ▸ body e)

open private Truth.inner from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAnswer

def FormulaCase (Γ : List (HF.Formula n)) (good : HF.Formula 1) (H U T D x y z : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i p σ v o, Pf Δ (.mem σ (f U)) 0 →
      Pf Δ (clause good i (f H) (f U) (f T) (f D) (f x) (f y) (f z) p σ v o) d

private theorem formulaIntro (sg : depth good ≤ 1000)
    (B : Base Γ) (addr : Address Γ k i x y z h r w) (hk : k ≤ 1)
    (body : 1 = k → FormulaCase Γ good H U T D x y z d) :
    Pf Γ (Strong.test (formula good) (four H U T D) i) (max d (2^229)+342) := by
  have q := formulaSize sg
  unfold Strong.test formula
  unfold formula at q
  refine openEach (d:=max d (2^229)+336) (q.trans (by decide)) ?_
  intro _ _ f1 j1 a _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+330) (q.trans (by decide)) ?_
  intro _ _ f2 j2 b _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+324) (q.trans (by decide)) ?_
  intro _ _ f3 j3 c _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+318) (q.trans (by decide)) ?_
  intro _ _ f4 j4 p _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+312) (q.trans (by decide)) ?_
  intro _ _ f5 j5 σ ls
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+306) (q.trans (by decide)) ?_
  intro _ _ f6 j6 v _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+300) (q.trans (by decide)) ?_
  intro _ _ f7 j7 o _
  rw [clauseMap]
  have J := Force.comp (Force.comp (Force.comp (Force.comp (Force.comp (Force.comp (j1) j2) j3) j4) j5) j6) j7
  have L := Strong.carry (Force.comp (j6) j7) ls
  refine formulaCase (d:=d) sg (B.map J) (addr.map J) hk ?_ _ _ _
  intro eq
  exact body eq J _ _ _ _ _ L

def TermCase (Γ : List (HF.Formula n)) (good : HF.Formula 1) (H U T D x y z : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i σ v, Pf Δ (.mem σ (f U)) 0 →
      Pf Δ (termClause good i (f H) (f U) (f T) (f D) (f x) (f y) (f z) σ v) d

private theorem termIntro (sg : depth good ≤ 1000)
    (B : Base Γ) (addr : Address Γ k i x y z h r w) (hk : k ≤ 1)
    (body : 0 = k → TermCase Γ good H U T D x y z d) :
    Pf Γ (Strong.test (term good) (four H U T D) i) (max d (2^229)+330) := by
  have q := termSize sg
  unfold Strong.test term
  unfold term at q
  refine openEach (d:=max d (2^229)+324) (q.trans (by decide)) ?_
  intro _ _ f1 j1 a _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+318) (q.trans (by decide)) ?_
  intro _ _ f2 j2 b _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+312) (q.trans (by decide)) ?_
  intro _ _ f3 j3 c _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+306) (q.trans (by decide)) ?_
  intro _ _ f4 j4 σ ls
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+300) (q.trans (by decide)) ?_
  intro _ _ f5 j5 v _
  rw [termClauseMap]
  have J := Force.comp (Force.comp (Force.comp (Force.comp (j1) j2) j3) j4) j5
  have L := Strong.carry (j5) ls
  refine termCase (d:=d) sg (B.map J) (addr.map J) hk ?_ _ _ _
  intro eq
  exact body eq J _ _ _ L

open private Row.Rejection.Probe.Calc.literalChoice
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval
open DecoderArithmetic.Values (num)

/-- The two nested tests in a bounded formula include a shifted less-than
comparison. Leave room for their cuts below the grammar limit of 2^239. -/
abbrev FormulaWork := 2^238 + 2^237 + 2^236
abbrev Work := FormulaWork + 100000

/-- Storage for either kind of grammar row. Each branch is proved at
the three supplied fields, independently of the choice of address. -/
theorem write (sg : depth good ≤ 1000) (B : Base Γ) (dom : Least.Domain Γ U A)
    (law : Pf Γ (Strong.law (test good (term good)) A S (four H U T D)) 0)
    (hk : k ≤ 1) (nx : AddSeed.Pf Γ (number x) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (fml : 1 = k → FormulaCase Γ good H U T D x y z Work)
    (obj : 0 = k → TermCase Γ good H U T D x y z Work) :
    Pf Γ (entryF k S x y z) (Work+30000) := by
  let N := (entryF k S x y z).imp .bot
  have j := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (Work+24000) := by
    refine pad (Row.Rejection.Probe.Calc.literalChoice (d:=Work+15000)
      (j:=k) (B.map j) (by omega) ?_) (by omega)
    intro m Δ f e t nt lab
    have j' := Force.comp j e
    refine pad (withNumericAddress (d:=Work+2000) (B.map j') nt lab
      (num j' nx) (num j' ny) (num j' nz) ?_) (by omega)
    intro l Θ g u i r w ni addr
    have J := Force.comp j' u
    have s := size sg (termSize sg)
    have a := formulaIntro (d:=Work) (H:=g (f H)) (T:=g (f T)) (U:=g (f U)) (D:=g (f D))
      sg (B.map J) addr hk (fun h {_ _ _} v => fml h (Force.comp J v))
    have b := termIntro (d:=Work) (H:=g (f H)) (T:=g (f T)) (U:=g (f U)) (D:=g (f D))
      sg (B.map J) addr hk (fun h {_ _ _} v => obj h (Force.comp J v))
    have p : Pf Θ (Strong.test (test good (term good)) (four (g (f H)) (g (f U))
        (g (f T)) (g (f D))) i) (Work+400) := by
      unfold Strong.test test
      rw [Line.rename_and]
      exact pad (a.andI b (fit (by
        rw [test,depth_and] at s
        simp only [Strong.test,depth_and,depth_rename]; omega))) (by decide)
    have le := carry J law
    rw [Strong.renameLaw,four_map] at le
    have inside := (dom.map J).mem (ni.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    have hit := Least.writeAt (s.trans (by decide)) le inside p
    have no := carry (Force.comp e u) (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at no
    rw [rename,entryMap] at no
    exact pad (ap no (entered hk addr hit)) (by decide)
  have sz := entrySize hk S x y z
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,N,depth,K]; omega

end Proof.Scan.Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
