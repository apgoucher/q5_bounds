import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstScan

/-! # Running the vector checks at the substitution packet's actual registers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad get extra ap carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate Output Issue contextAt remainingPrice chooseLabel)
open Row.Unary.Subst.Finite (field fieldMap fieldBound Compressed)
open Recognize (site)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m u d j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {N V L R z a b v l M h : Fin n} {α β γ : E} {p : P}

open Logic.Special.Counter (separateSum)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Logic.Special.Counter.pushOutput from Q5Bounds.Q5.Lower.Frontend.CodeRowTableSix

def Scan.Run : Prop :=
  ∀ {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
    {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
    {N V L R z a b x y : Fin n}, Scan Γ t f ρ N V L R z a b x y →
      Fits Γ (t.view f Aux.checks) (2^237+2^235+2^233)

theorem scanPacket (run : Scan.Run) :
    Need fun Γ _ σ => Fits Γ (check.view σ MatrixEval.RejectPath.Unary.extraCheck) bound := by
  intro n Γ f formula c d v h k z R l C M w u L Z l₀ D M₀ r bounds _ _ small _ σ
  have out := u.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (r:=r) bounds small
  rw [Aux.same]
  refine Fits.pad (Stage.fourChecks (d:=2^237+2^235+2^233+24) out.1.lim ?_) (by decide)
  intro m Δ g j a b x y ha hb hx hy
  have p := u.map j
  obtain ⟨_,_,wide⟩ := p.range
  have q := wide.span
  have e : Pf Δ (empty (g z)) 24 := by
    have s := q.zero
    rw [numeralF] at s
    exact s.enlarge (by decide) le_rfl
  have less := (separateSum (lookupBase.map p.scope) q.nz q.nx q.ni q.ny q.na q.nr
    q.first q.last q.hit).1
  let ρ := Stage.args4 (g ∘ σ) a b x y
  let ext := Force.addContext Δ (empty (g z))
  have o := Logic.Special.Counter.pushOutput (out.1.map j) a 16 (by decide)
  have o := Logic.Special.Counter.pushOutput o b 17 (by decide)
  have o := Logic.Special.Counter.pushOutput o x 18 (by decide)
  have o := Logic.Special.Counter.pushOutput o y 19 (by decide)
  have book : Book Δ check.four ρ (g ∘ f) (g d) (g v) (g L) (g R) :=
    ⟨p.scope,p.paid,.reg ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩ q.nr,g l,g M,g C,g w,o,p.data⟩
  have inputs : Scan (empty (g z)::Δ) check.four ρ (g ∘ f) (g d) (g v) (g L) (g R)
      (g z) a b x y :=
    ⟨book.map ext,⟨.there (.there (.there (.here))),rfl,rfl⟩,⟨.there (.there (.here)),rfl,rfl⟩,⟨.there (.here),rfl,rfl⟩,⟨.here,rfl,rfl⟩,
      (carry ext ha.num).arithmetic,(carry ext hb.num).arithmetic,
      (carry ext hx.num).arithmetic,(carry ext hy.num).arithmetic,
      AddSeed.extra (empty (g z)) q.nz,get List.mem_cons_self,
      AddSeed.extra (empty (g z)) less |>.enlarge (by decide) (by decide)⟩
  intro size
  exact pad ((run inputs size).inlineProof e) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
