import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflLaw
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermUnique

/-! # Reading the two operands of a fixed atomic formula in a supplied diagram -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Row Row.Rejection Row.Rejection.Probe.Logic Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms
local notation "memAt" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
local notation "atomTest" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
open private Equal.branches Equal.row Equal.rowMap Equal.compare
  from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCommon
variable {op : Nat} {h w i' j' : Fin n}

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Unary.Alignment (equalAt equalMap equalUse)
open GuardRewrite (Bi)
variable {ρ : Fin 6 → Fin n}

open private Line.diagram_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.both from Q5Bounds.Q5.Lower.Frontend.CodeLineInvariant
open private Equal.forwardAt from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflDiagram
open private Quantified.takeGuard Quantified.reverseAt
  from Q5Bounds.Q5.Lower.Frontend.CodeLogicRowDiagram
variable {R : HF.Formula 1} {Λ : List (HF.Formula 0)}

theorem atomicReading (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Supplied Γ R ρ Λ)
    (live : Pf Γ (.mem s (ρ 2)) 8192) (hk : op = 2 ∨ op = 3) (H : Atomic Γ op a i j) :
    Pf Γ (law (sat (ρ 2) (ρ 3) a s) (meaning op (ρ 4) s i j)) (2^232+8192) := by
  obtain ⟨_,_,_,tag,out,_⟩ := H.code
  have truth := Gate.atomShort (D:=ρ 3) A G live H.parent hk tag out
  have sm := fit (p:=law (sat (ρ 2) (ρ 3) a s) (entry (ρ 3) a s)) (by
    simp only [law,depth_and,depth,satDepth,DecoderLookup.entryDepth]
    decide)
  have sz : depth (rename (three s a (ρ 4)) atomTest) ≤ 2000 := by
    rw [depth_rename]
    decide +kernel
  have diag := B.diagram
  have bnd := Line.diagram_depth
  unfold Line.diagramF at diag bnd
  obtain ⟨uu,rr⟩ := Quantified.takeGuard diag s live bnd
  obtain ⟨vv,tt⟩ := Quantified.takeGuard (e:=512) uu a (by rw [Line.rename_number]; exact H.parent) rr
  have f := Equal.forwardAt vv tt
  have b := Quantified.reverseAt vv tt
  rw [Line.rename_comp,SetArithmetic.three_map] at f b
  have h := meaningSize op (ρ 4) s i j
  have l := H.unfolded (Gate.baseContext A G) hk sz (h.trans (by decide))
  have r := H.enter hk (h.trans (by decide)) sz
  let P := sat (ρ 2) (ρ 3) a s
  let Q := meaning op (ρ 4) s i j
  have u := ap (extra P l) (ap (extra P f)
    (ap (extra P (truth.left sm)) (get (d:=0) List.mem_cons_self)))
  have v := ap (extra Q (truth.right sm)) (ap (extra Q b)
    (ap (extra Q r) (get (d:=0) List.mem_cons_self)))
  have u' := Recognize.close ((satDepth ..).le.trans (by decide)) (h.trans (by decide)) u
  have v' := Recognize.close (h.trans (by decide)) ((satDepth ..).le.trans (by decide)) v
  exact pad (u'.andI v' (fit (by simp only [depth_and,depth,satDepth];omega))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
