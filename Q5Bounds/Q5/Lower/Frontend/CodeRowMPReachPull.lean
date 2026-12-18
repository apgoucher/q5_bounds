import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachDiv

/-! # From arithmetic cancellation to removing an address from the path

Open both product graphs, retaining their exact modulus expressions.
Supply the resulting equations and side conditions together as hypotheses
for the arithmetic deduction. This needs just one change of rank. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open _root_.Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure (modulus modulusMap divMap divSize)
open SetArithmetic (rename)
open GraphKit (depth depth_ex)
open Strong (Pf pad get carry bind room fit)
open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private DecoderArithmetic.Path.boundMap DecoderArithmetic.Path.multipleMap
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

def Cancel := ∀ {n : Nat} {Γ : List (HF.Formula n)} {a y M D B x v w l : Fin n},
    Base Γ → AddSeed.Pf Γ (modulus a M D) 0 → AddSeed.Pf Γ (modulus y M B) 0 →
    AddSeed.Pf Γ (prodF D x w) 0 → AddSeed.Pf Γ (prodF B v w) 0 →
    AddSeed.Pf Γ (number x) 0 → AddSeed.Pf Γ (number v) 0 → AddSeed.Pf Γ (number l) 0 →
    AddSeed.Pf Γ (number a) 0 → AddSeed.Pf Γ (number y) 0 → AddSeed.Pf Γ (number M) 0 →
    AddSeed.Pf Γ (DecoderArithmetic.Path.multiple l M) 0 →
    AddSeed.Pf Γ (DecoderArithmetic.Path.bound a l) 0 →
    AddSeed.Pf Γ (DecoderArithmetic.Path.bound y l) 0 →
    AddSeed.Pf Γ ((HF.Formula.eq a y).imp .bot) 0 →
    AddSeed.Pf Γ (DecoderArithmetic.Path.divides a M v) (2^233)

variable {n : Nat} {Γ : List (HF.Formula n)} {a y M D B x v w l : Fin n}

private theorem cancelRows (C : Cancel) (A : Base Γ)
    (ha : Pf Γ (modulus a M D) 24) (hy : Pf Γ (modulus y M B) 24)
    (h : Pf Γ (prodF D x w) 2000) (g : Pf Γ (prodF B v w) 2000)
    (nx : Pf Γ (number x) 512) (nv : Pf Γ (number v) 512) (nl : Pf Γ (number l) 512)
    (na : Pf Γ (number a) 512) (ny : Pf Γ (number y) 512) (nM : Pf Γ (number M) 512)
    (common : Pf Γ (DecoderArithmetic.Path.multiple l M) 48)
    (ba : Pf Γ (DecoderArithmetic.Path.bound a l) 160)
    (by' : Pf Γ (DecoderArithmetic.Path.bound y l) 144)
    (neq : Pf Γ ((HF.Formula.eq a y).imp .bot) 256) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2000 + 2^233) := by
  let rows := [modulus a M D, modulus y M B, prodF D x w, prodF B v w,
    number x, number v, number l, number a, number y, number M,
    DecoderArithmetic.Path.multiple l M, DecoderArithmetic.Path.bound a l,
    DecoderArithmetic.Path.bound y l, (HF.Formula.eq a y).imp .bot]
  have i : Force.extend id Γ (rows ++ Γ) :=
    fun z hz => List.mem_append_right _ (Force.sameContext Γ z hz)
  have row (j : Fin 14) : AddSeed.Pf (rows ++ Γ) (rows.get j) 0 :=
    AddSeed.get (List.mem_append_left Γ (List.get_mem rows j))
  have out := @C n (rows ++ Γ) a y M D B x v w l (A.map i)
    (row 0) (row 1) (row 2) (row 3) (row 4) (row 5) (row 6)
    (row 7) (row 8) (row 9) (row 10) (row 11) (row 12) (row 13)
  refine out.supplyAll (show AddSeed.K ≤ Strong.K by decide) ?_
  simp only [rows,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨pad ha (by decide), pad hy (by decide), h, g, pad nx (by decide), pad nv (by decide),
    pad nl (by decide), pad na (by decide), pad ny (by decide), pad nM (by decide),
    pad common (by decide), pad ba (by decide), pad by' (by decide), pad neq (by decide),
    fun _ hz => get hz⟩

private theorem cancelProduct (C : Cancel) (U : Update Γ y l M v w)
    (h : Pf Γ (DecoderArithmetic.Path.product x a M w) 24)
    (nx : Pf Γ (number x) 512) (na : Pf Γ (number a) 512)
    (ba : Pf Γ (DecoderArithmetic.Path.bound a l) 160)
    (neq : Pf Γ ((HF.Formula.eq a y).imp .bot) 256) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2400 + 2^233) := by
  refine pad (openMul (p:=DecoderArithmetic.Path.divides a M v) (e:=2200+2^233)
    U.scale.base h ((divSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i D ha m₁
  rw [divMap]
  have V := U.map i
  refine pad (openMul (p:=DecoderArithmetic.Path.divides (f a) (f M) (f v))
    (e:=2000+2^233) V.scale.base V.scale.mul ((divSize ..).trans (by decide)) ?_) (by decide)
  intro k Θ g j B hy m₂
  rw [divMap]
  have ha' := carry j ha
  rw [modulusMap] at ha'
  have m₁' := carry j m₁
  rw [Line.rename_prod] at m₁'
  have t := Force.comp i j
  have W := U.map t
  have ba' := carry t ba
  rw [DecoderArithmetic.Path.boundMap] at ba'
  have neq' : Pf Θ ((HF.Formula.eq (g (f a)) (g (f y))).imp .bot) 256 := carry t neq
  have nx' := num t nx
  have na' := num t na
  exact cancelRows C W.scale.base ha' hy m₁' m₂ nx' W.scale.nv W.nl na' W.scale.ny
    W.scale.nM W.common ba' W.low neq'

theorem pullOfCancel (C : Cancel) : Pull := by
  intro n Γ y M v w a l S nl common low na ba neq h
  let U : Update Γ y l M v w := ⟨S,nl,common,low⟩
  let q := DecoderArithmetic.Path.factor a.succ M.succ w.succ
  have s := divSize a M w
  have b : price q ≤ Strong.K := by
    change depth (ex q) ≤ 1200 at s
    rw [depth_ex] at s
    exact fit (by omega)
  have z : Pf (q :: Γ.map (rename Fin.succ)) q 0 := get List.mem_cons_self
  have i := bind Γ q
  have ba' := carry i ba
  rw [DecoderArithmetic.Path.boundMap] at ba'
  refine pad (h.exE (p:=q) (q:=DecoderArithmetic.Path.divides a M v) (e:=2400+2^233) ?_
    (room (s.trans (by decide))) (room ((divSize ..).trans (by decide)))) (by decide)
  rw [divMap]
  exact cancelProduct (x:=0) C (U.map i) (z.right b) (pad (z.left b) (by decide))
    (num i na) ba' (carry i neq)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end
