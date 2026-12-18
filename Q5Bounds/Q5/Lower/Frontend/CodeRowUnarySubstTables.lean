import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReady

/-! # Choosing the five-family countertable before the search limit

Temporary number hypotheses allow the arithmetic lemmas to operate
at the smaller rank. The arity and vector are paired only once, before
Separation. The packet retains that same pairing equation at every scan.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (join withLength)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num)
open SetArithmetic (rename)
open Recognize (site)
open Row.Unary.Subst (Countertables)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem tables (checks : Checks) : Countertables := by
  intro n Γ f formula c d v x y r z e paid tag nz zero nc nd nv nx ny denied run
  have A := lookupBase.map e
  have zero' : AddSeed.Pf Γ (numeralF z 0) 24 := by
    rw [numeralF]
    exact zero.arithmetic
  let Q := number v
  have a := Force.addContext Γ Q
  suffices Pf (Q :: Γ) .bot (2^239+100000+2^228) from pad (this.inlineProof nv) (by decide)
  refine withWide (v:=v) (A.map a) (num a nz.arithmetic) (AddSeed.extra Q zero')
    (Strong.extra Q nx) (Strong.extra Q ny) (AddSeed.get List.mem_cons_self)
    (Strong.extra Q nd) ?_
  intro m Δ g i R u b nr sp
  have j := Force.comp a i
  refine pad (withLength (d:=2^239+85000) (Force.comp e j) nr ?_) (by decide)
  intro k Θ h j₀ len nl cap
  have tr := Force.comp j j₀
  have span := sp.map j₀
  refine pad (Logic.Special.Counter.join (d:=2^239+75000) (A.map tr) span.nd span.nv ?_) (by decide)
  intro Ξ j₁ _ pair
  have ext := Force.comp tr j₁
  have scp := Force.comp e ext
  refine pad (build (q:=.bot) (d:=2^239+4096)
    (lookupBase.map scp) (decoderGround.map scp) (paid.map ext)
    (num j₁ (num j₀ nr)) (num j₁ nl)
    (h (g (f (site 4)))).succ (h (g (f (site 3)))).succ pair (of_decide_eq_true rfl) ?_) (by decide)
  intro k₁ Φ t j₂ s M w C packet nm nw nC succ data
  have total := Force.comp ext j₂
  have no := Strong.carry total denied
  rw [rename,requestMap,rename] at no
  have tag' := Strong.carry total tag
  rw [Line.rename_num] at tag'
  let F := t ∘ Fin.succ ∘ h ∘ g
  have record : Record Φ formula (F ∘ f) (F c) (F d) (F v) (F x) (F y) (F z)
      (t (h R).succ) (t len.succ) C M w :=
    ⟨Force.comp e total,paid.map total,tag'.arithmetic,MP.numMap total nc,
      (cap.map j₁).map j₂,⟨t (h u).succ,t (h b).succ,(span.map j₁).map j₂⟩,num j₂ (num j₁ nl),
      nm,nw,nC,succ,data,no⟩
  exact run total s packet.index (record.missing checks packet)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
