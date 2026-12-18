import Q5Bounds.Q5.Lower.GraphOuter

/-! # The arithmetic test and its fixed graph setup -/

namespace Q5Bounds.Q5.Lower.Fixed
open YesMetaZFC.Logic.FirstOrder
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)

abbrev Check := Formula sig [N,N] []

abbrev setup (ts : List GraphKit.Test) := GraphKit.sentence (GraphKit.standard ts)

end Q5Bounds.Q5.Lower.Fixed
