import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagIndex
/-! # Opening the native address at a specified result

The successor used by the modulus supplies the final bound by the
membership of z in its own successor. The computed output z is
retained throughout rather than replaced by a fresh variable.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

open MP.Witness.Reach.Pure (address addrSize addressEq litEq)
open MP.Witness.Reach.Grow (midEq)
open private Flag.readTwo Flag.assumeRows Flag.assembled
  from Q5Bounds.Q5.Lower.Frontend.CodeRowFlagIndex

private theorem beforeSucc (A : Base Γ) (sz : Pf Γ (successor z l) 0) :
    Pf Γ (.mem z l) 512 := by
  let P := successor z l
  have E := (A.map (Force.addContext Γ P)).facts.data.basis.env
  have b := AddAdvance.selfMember (a:=z) (b:=l) E (AddSeed.get List.mem_cons_self)
  exact pad ((b.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof sz)
    (by decide)

theorem openAddress (A : Base Γ) (na : Pf Γ (number a) 512)
    (nl : Pf Γ (number l) 512) (sz : Pf Γ (successor z l) 0)
    (v : Pf Γ (address a z) 0) (sm : depth Q ≤ 2^50)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ o i j p t, IndexRows Δ (f a) (f l) o i j p t (f z) →
      Pf Δ (rename f Q) h) : Pf Γ Q (h+10000) := by
  have sv := addrSize a z
  rw [addressEq] at v sv
  refine pad (Flag.readTwo (h:=h+8000) v sv sm ?_) (by omega)
  intro Θ j eo m p₃ _ mu
  rw [midEq] at m mu
  refine pad (Flag.readTwo (h:=h+7000) m mu (by rw [depth_rename];exact sm) ?_) (by omega)
  intro Ξ k ea u p₂ _ su
  rw [litEq] at u su
  refine pad (Flag.readTwo (h:=h+6000) u su (by simp only [depth_rename];exact sm) ?_) (by omega)
  intro Λ r ei ej p₁ _ _
  have kr := Force.comp k r
  have jr := Force.comp j kr
  have b := A.map jr
  have o := carry kr eo
  have t := carry r p₂
  have p := carry kr p₃
  rw [Line.rename_num] at o
  rw [Line.rename_pair] at t p
  let B := HF.Formula.mem z.succ.succ.succ.succ.succ.succ l.succ.succ.succ.succ.succ.succ
  have g := Force.addContext Λ B
  have jg := Force.comp jr g
  have lt := beforeSucc A sz
  let y := l.succ.succ.succ.succ.succ.succ
  have u₀ := Order.AtRank.refl (k:=Strong.K) (by decide) b.eq y
  have rows := Flag.assembled (x:=3) (y:=y) (o:=5) (i:=1) (j:=0) (p:=2) (t:=4)
    (z:=z.succ.succ.succ.succ.succ.succ) (b.map g)
    (MP.Witness.Reach.num jg na) (MP.Witness.Reach.num jg nl)
    (extra B o) (extra B ei) (extra B ej) (extra B p₁) (extra B t) (extra B p)
    (extra B (carry r ea)) (extra B (pad u₀ (by decide))) (get List.mem_cons_self)
  refine pad ((Flag.assumeRows (h:=h)  rows ?_).inlineProof
    (carry jr lt)) (by omega)
  intro Ω incl facts
  rw [Line.rename_comp,Line.rename_comp]
  have out := body (Force.comp jg incl) 5 1 0 2 4 facts
  exact out

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
