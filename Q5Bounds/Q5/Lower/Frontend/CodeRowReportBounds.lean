import Q5Bounds.Q5.Lower.Frontend.CodeRowReportShared

/-! # Descending the decoded pair tree below the chosen limit -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open MP.Witness.Mismatch (denied)
open Trail (Small)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

structure Parts (Γ : List (HF.Formula n)) (x y z : Fin n) : Prop where
  left : Pf Γ (number x) 48
  right : Pf Γ (number y) 48
  eq : Pf Γ (pairF x y z) 48

theorem Parts.map (b : Parts Γ x y z) (e : Force.extend f Γ Δ) :
    Parts Δ (f x) (f y) (f z) := by
  have g := carry e b.eq
  rw [Line.rename_pair] at g
  exact ⟨Values.num e b.left, Values.num e b.right,g⟩

theorem Parts.atFork (Γ : List (HF.Formula n)) (z : Fin n) :
    Parts (MP.Witness.fork Γ z) 1 0 z.succ.succ := by
  have a : Pf (MP.Witness.fork Γ z) (components 1 0 z.succ.succ) 0 := get List.mem_cons_self
  have s : price (components 1 0 z.succ.succ) ≤ AddSeed.K := by
    simp only [price,components,depth_and,MP.Tag.size,AddAdvance.numDepth]
    decide
  have r : price (andF (number (0 : Fin (n+2))) (pairF 1 0 z.succ.succ)) ≤ AddSeed.K := by
    simp only [price,depth_and,MP.Tag.size,AddAdvance.numDepth]
    decide
  exact ⟨pad (a.left s) (by decide),(a.right s).left r,(a.right s).right r⟩

/-- A single level costs a pair of weak bounds and their composition
with the old strict bound. Neither component needs to be positive. -/
theorem Parts.below (b : Parts Γ x y z) (A : Base Γ)
    (nl : Pf Γ (number L) 0) (nz : Pf Γ (number z) 48) (h : Pf Γ (.mem z L) d) :
    Pf Γ (.mem x L) (d+2^224) ∧ Pf Γ (.mem y L) (d+2^224) := by
  have r := Commutative.pair A.facts (pad b.right (by decide)) b.eq
  have k := pad nz (show 48 ≤ 512 by decide)
  have u := pad nl (show 0 ≤ 512 by decide)
  exact ⟨pad (MP.Strict.weakStrict A.facts k u r.1 h) (by omega),
    pad (MP.Strict.weakStrict A.facts k u r.2 h) (by omega)⟩

theorem smallOf (A : Base Γ) (nl : Pf Γ (number L) 0) (nx : Pf Γ (number x) 48)
    (h : Pf Γ (.mem x L) d) (s : d ≤ 2^229) : Small Γ L x (2^230) := by
  have k := Force.addContext Γ (HF.Formula.mem x L)
  have r := ltFrom (A.facts.map k) (pad (extra _ nx) (by decide))
    (pad (extra _ nl) (by decide)) (get List.mem_cons_self)
  exact ⟨nx.enlarge (by decide) (by decide),
    (r.inlineProof h).enlarge (by decide) (by omega)⟩

theorem tag28 (A : Base Γ) (a : Pf Γ (numeralF x 28) 0) (b : Pf Γ (.eq y x) 0) :
    Pf Γ (numeralF y 28) 20000 := by
  have E := A.facts.data.basis.env
  have s : AddAdvance.Agree Γ (fun _ : Fin 1 => x) (fun _ => y) 5 :=
    fun _ => ⟨E.symm b, pad b (by decide)⟩
  have z := literalSizeAll (0 : Fin 1) 28
  have g := AddAdvance.congrFull E (numeralF 0 28) (z.trans (by decide)) _ _ s (by decide)
  rw [Line.rename_num,Line.rename_num] at g
  exact pad (ap g a) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
