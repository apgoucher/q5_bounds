import Q5Bounds.Q5.Lower.Frontend.CodeRowTableLength

/-! # Obtaining all three address guards from one sum comparison -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open AddSeed (Pf pad)
variable {n j : Nat} {Γ : List (HF.Formula n)} {z a p b h R l i r w t : Fin n}

theorem separateSum (A : Base Γ)
    (_nz : Pf Γ (number z) 512) (_na : Pf Γ (number a) 512)
    (np : Pf Γ (number p) 512) (_nb : Pf Γ (number b) 512)
    (nh : Pf Γ (number h) 512) (nR : Pf Γ (number R) 512)
    (first : Pf Γ (plus z a p) 48) (last : Pf Γ (plus p b h) 48)
    (lt : Pf Γ (.mem h R) 48) :
    Pf Γ (.mem z R) (2^225) ∧ Pf Γ (.mem a R) (2^225) ∧ Pf Γ (.mem b R) (2^225) := by
  have F := A.facts
  have lp := MP.Strict.weakStrict F nh nR (Commutative.firstSum F.data F.compare F.difference last) lt
  have lb := MP.Strict.weakStrict F nh nR
    (Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference last) lt
  have lz := MP.Strict.weakStrict F np nR (Commutative.firstSum F.data F.compare F.difference first) lp
  have la := MP.Strict.weakStrict F np nR
    (Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference first) lp
  exact ⟨pad lz (by decide),pad la (by decide),pad lb (by decide)⟩

theorem Span.contains (q : Span Γ R z p h a b) (A : Base Γ)
    (len : Length Γ R l) (addr : Alignment.Address Γ j i z a b t r w) (hj : j < 31) :
    Strong.Pf Γ (.mem i l) (2^225+500) := by
  obtain ⟨u,v,c⟩ := separateSum A q.nz q.nx q.ni q.ny q.na q.nr q.first q.last q.hit
  exact len.bound A addr hj (u.enlarge (by decide) le_rfl) (v.enlarge (by decide) le_rfl)
    (c.enlarge (by decide) le_rfl)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
