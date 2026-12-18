import Q5Bounds.Q5.Lower.Frontend.CodeSiteParseMultiple

/-! The additional arithmetic laws requested at the decoding site. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction

def extras : List (HF.Formula 1) :=
  [closedAtInput NumberSetup.seed, closedAtInput (RawSeparate.sepF DecoderLookup.mpTest),
   closedAtInput (RawSeparate.sepF test)]

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
