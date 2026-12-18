import Q5Bounds.Q5.Lower.Frontend.CodeRowTableAllBase

/-! # Running a comparison rule under the scanner's six registers

The output table, its radius, and the stability argument all travel
through the same extension. The rule sees the actual registers of
that extension and the price appropriate to its comparison mode.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Calc (Tree)
open Recognize (site)

variable {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n} {μ : Mode n}
  {L R l M c v : Fin n} {p : P}

abbrev SixOperands (p : P) : Prop :=
  ∀ {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
    {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n} {μ : Mode n}
    {z a b x y k : Fin n}, Live Γ t f ρ μ z →
    Tree Γ t.slots f t.reg (.var 16) a 3 → Tree Γ t.slots f t.reg (.var 17) b 3 →
    Tree Γ t.slots f t.reg (.var 18) x 3 → Tree Γ t.slots f t.reg (.var 19) y 3 →
    Tree Γ t.slots f t.reg (.var 20) k 3 → μ.Stable Γ ρ → Fits Γ (t.view f p) μ.cap

theorem Live.launch (scope : Force.extend ρ seeded Γ) (paid : Paid Γ additional)
    (out : Output Γ t f L R l M c v) (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (data : μ.Holds Γ ρ l M v) (stable : μ.Stable Γ ρ) (run : SixOperands p) :
    Stage.Test Γ t f L p μ.cap := by
  intro w Δ g e z a b x y k hz ha hb hx hy hk
  have i := Force.comp scope e
  have h := data.map e
  have s := atSix (out.map e) (radius.map e) (contextAt i) (decoderGround.map i)
    h.contents z a b x y k hz
  have ready : Live Δ t.six (Stage.args6 (g ∘ f) z a b x y k) (g ∘ ρ) (μ.lift g) z :=
    ⟨i,paid.map e,s.pos,g L,g R,g l,g M,g c,g v,(out.map e).six z a b x y k,s.radius,h⟩
  rw [← Mode.cap_lift g μ]
  refine run ready (a:=a) (b:=b) (x:=x) (y:=y) (k:=k) ?_ ?_ ?_ ?_ ?_ (stable.map e)
  · exact .reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ha.num.arithmetic
  · exact .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ hb.num.arithmetic
  · exact .reg ⟨.there (.there .here),rfl,rfl⟩ hx.num.arithmetic
  · exact .reg ⟨.there .here,rfl,rfl⟩ hy.num.arithmetic
  · exact .reg ⟨.here,rfl,rfl⟩ hk.num.arithmetic

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
