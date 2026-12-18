import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround

/-! # The induction formula for term totality

Fix the table T and live stack σ throughout the numerical induction.
The single Separation test asserts totality at all smaller term indices.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex)

variable {n m : Nat}

def total (T i σ : Fin n) := ex (tripleF T.succ i.succ σ.succ 0)

theorem totalMap (f : Fin n → Fin m) (T i σ : Fin n) :
    rename f (total T i σ) = total (f T) (f i) (f σ) := rfl

theorem totalSize (T i σ : Fin n) : depth (total T i σ) = 33 := rfl

def predicate : HF.Formula 5 := total 1 0 2

def test := Strong.before predicate

theorem testSize : depth test = 35 := by
  rw [test,Strong.beforeDepth,predicate,totalSize]

def law := RawSeparate.sepF test

theorem lawSize : depth law = 51 := by
  rw [law,DecoderLookup.lawDepth,testSize]

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
