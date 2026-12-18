import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBoolean
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTop

/-! # Starting the interpretation on the actual numerical witness

The numeral zero is also the code of variable zero, since J(0,0)=0.
The operational head equation and the numerical answer row therefore
supply the two sides of the assignment at the same code.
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

open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {S : Fin 6 → Fin n} {ν : Fin n}

theorem zeroTagged (A : Base Γ) (nz : Pf Γ (number z) 0)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0) :
    Pf Γ (tagged 0 z z) 6036 := by
  have p := Tag.Scheme.zeroPair A nz.arithmetic zero
  let P := pairF z z z
  have h := Row.Rejection.Gate.taggedAt (Γ:=P::Γ) (t:=z) (x:=z) (a:=z) (k:=0)
    (by decide) (extra P (zero.enlarge (by decide) le_rfl)) (get List.mem_cons_self)
  exact h.inlineProof p

theorem headValue (B : Tag.Book Γ G S) (paid : Order.closed n adjoinF ∈ Γ)
    (nz : Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (head : Pf Γ (.mem w (S 2)) 0) (stack : Pf Γ (ordered w ν σ) 0)
    (live : Pf Γ (.mem σ (S 2)) 0) :
    Pf Γ (tripleF (S 4) z σ w) (2^232) := by
  have ez : Pf Γ (empty z) 0 := by
    rw [numeralF] at zero
    exact zero.enlarge (by decide) le_rfl
  let P := tagged 0 z z
  have e := Force.addContext Γ P
  have q := Row.Unary.Lookup.top (i:=z) (a:=z) (B.basis.map e) (B.ground.map e)
    (.tail _ paid) (extra P (pad B.terms (by decide))) (extra P (pad live (by decide)))
    (extra P head) (extra P stack) (extra P (pad nz (by decide)))
    (get List.mem_cons_self) (extra P ez)
  exact pad (q.inlineProof (zeroTagged B.basis nz zero)) (by decide)

theorem assignedHead (sg : depth good ≤ 1000) (B : Tag.Book Γ G S)
    (paid : Order.closed n adjoinF ∈ Γ)
    (nz : Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (one : AddSeed.Pf Γ (numeralF o 1) 0) (nw : Pf Γ (number w) 0)
    (head : Pf Γ (.mem w (S 2)) 0) (stack : Pf Γ (ordered w ν σ) 0)
    (live : Pf Γ (.mem σ (S 2)) 0) (hit : Pf Γ (CanHit good 0 z a w) d) :
    Pf Γ (Assigned good (S 4) σ o z a) (max d (2^232)+256) := by
  have value := headValue B paid nz zero head stack live
  have tag := zeroTagged B.basis nz zero
  rw [numeralF] at zero
  have add := DecoderArithmetic.Unpair.sumZero B.basis.facts.data.basis.env
    nz.arithmetic (AddSeed.pad zero (by decide))
  have r := assignedAtIntro (d:=max d (2^232)) sg
    (pad nw (by omega)) (pad nz (by omega)) (add.enlarge (by decide) (by omega))
    (pad tag (by omega)) (pad value (by omega)) (pad tag (by omega)) (pad hit (by omega))
  exact pad (assignedOne sg B.basis (zero.enlarge (by decide) le_rfl)
    (one.enlarge (by decide) le_rfl) r) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
