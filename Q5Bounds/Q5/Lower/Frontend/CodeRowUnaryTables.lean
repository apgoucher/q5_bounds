import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReady

/-! # Choosing a unary countertable before the search limit -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Span Length withLength)
open MP.Witness.Reach (Base)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num carry succMap)
open SetArithmetic (rename)
open Logic (Paid)
open Recognize (site)
open Row.Unary.Alignment (scanned scannedMap Countertables)
open Row.Unary.Alignment.Finite (Compressed)
open Trail (Fits Small)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem tables (checks : Checks) : Countertables := by
  intro n Γ f head c d v x y a r N e paid tag nv zero nc nd nx ny next arity _ denied run
  have A := lookupBase.map e
  have z : AddSeed.Pf Γ (numeralF v 0) 24 := by
    rw [numeralF]
    exact zero.arithmetic
  refine pad (withWide (e:=2^238+100000) A nv.arithmetic z nx ny nv.arithmetic nd ?_) (by decide)
  intro m Δ g i R u b nr sp
  have j := Force.comp e i
  refine pad (withLength (d:=2^238+85000) j nr ?_) (by decide)
  intro k Θ h j₀ len nl cap
  have tr := Force.comp i j₀
  have scp := Force.comp e tr
  refine pad (build (head:=head) (q:=.bot) (d:=2^238+4096+4096)
    (lookupBase.map scp) (decoderGround.map scp) (paid.map tr) (num j₀ nr) nl
    (h (g (f (site 4)))) (h (g (f (site 3)))) (h (g N)) (of_decide_eq_true rfl) ?_) (by decide)
  intro k₁ Φ t j₁ s M w C packet nm nw nC succ data
  have total := Force.comp tr j₁
  have span := (sp.map j₀).map j₁
  have no := Strong.carry total denied
  rw [rename,scannedMap,rename] at no
  have tag' := Strong.carry total tag
  rw [Line.rename_num] at tag'
  let F := t ∘ h ∘ g
  have eq : F d = (if head then F N else F c) := by rw [arity]; split <;> rfl
  have record : Record Φ head (F ∘ f) (F c) (F d) (F v) (F x) (F y) (F N)
      (t (h R)) (t len) C M w :=
    ⟨Force.comp e total,paid.map total,tag'.arithmetic,MP.numMap total nc,
      succMap total next.arithmetic,eq,cap.map j₁,⟨t (h u),t (h b),span⟩,num j₁ nl,
      nm,nw,nC,succ,data,no⟩
  exact run total s packet.index (record.missing checks packet)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
