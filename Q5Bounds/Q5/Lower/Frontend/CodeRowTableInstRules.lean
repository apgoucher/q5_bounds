import Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstSix

/-! # Closing the replacement and free-variable clauses of both logical scans -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Trail (Stage)
open Source.Forcing.Arithmetic.Test (numeralF)
open Special.Alignment (Directory)

namespace Special.Counter

def Fixed : Prop :=
  Need fun Γ L σ => Stage.Test Γ stage σ L Stage.Clause.fixed remainingPrice

def Insert : Prop :=
  Need fun Γ L σ => Stage.Test Γ stage σ L Stage.Clause.insert remainingPrice

theorem fixedRule : Fixed := by
  intro n Γ f k x z a b r l c M v data L Z l₀ D M₀ h o p q u w bounds _ _ _ _ _ _ sc _ σ m Δ g ext
  obtain ⟨i,j,sp⟩ := data.span
  have out := queryOutput (f:=f) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (h:=h)
    (t:=if k = 0 then o else x) (o:=o) (a:=a) (b:=b) (p:=p) (q:=q) (u:=u) (w:=w)
    (lookupBase.map data.scope) bounds sp.nr data.size data.factor data.value data.succ
    data.length sc
  exact fixedTest (contextAt data.scope) (decoderGround.map data.scope)
    (Directory.plain data.table a b) out.1 out.2 ext

theorem insertRule : Insert := by
  intro n Γ f k x z a b r l c M v data L Z l₀ D M₀ h o p q u w bounds _ no lit _ _ _ sc _ σ m Δ g ext
  have hk := data.kind
  have split : k = 0 ∨ k = 1 := by omega
  rcases split with rfl|rfl
  · exact skipTest (L:=L) (lookupBase.map data.scope)
      (replacement (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D₀:=D) (M₀:=M₀) (h:=h)
        (x:=o) (o:=o) (a:=a) (b:=b) (p:=p) (q:=q) (u:=u) (s:=w)
        (R:=r) (l:=l) (c:=c) (M:=M)) no lit ext
  obtain ⟨i,j,sp⟩ := data.span
  have out := queryOutput (f:=f) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (h:=h)
    (t:=x) (o:=o) (a:=a) (b:=b) (p:=p) (q:=q) (u:=u) (w:=w)
    (lookupBase.map data.scope) bounds sp.nr data.size data.factor data.value data.succ
    data.length sc
  exact insertTest (contextAt data.scope) (decoderGround.map data.scope)
    (Directory.plain data.table a b) out.1 out.2 data.term
    (replacement (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D₀:=D) (M₀:=M₀) (h:=h)
      (x:=x) (o:=o) (a:=a) (b:=b) (p:=p) (q:=q) (u:=u) (s:=w)
      (R:=r) (l:=l) (c:=c) (M:=M)) ext

end Special.Counter

namespace Vac
open Special.Counter (queryOutput remainingPrice fixedTest contextAt skipTest replacement)

def Fixed : Prop :=
  Need fun Γ L σ => Stage.Test Γ Special.Counter.stage σ L Stage.Clause.fixed remainingPrice

def Insert : Prop :=
  Need fun Γ L σ => Stage.Test Γ Special.Counter.stage σ L Stage.Clause.insert remainingPrice

theorem fixedRule : Fixed := by
  intro n Γ f e i x c r l M v b data len A L Z l₀ D M₀ h o a b₀ z w bounds _ _ _ _ _ _ sc _ m Δ g ext
  have out := queryOutput (f:=f) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (h:=h) (t:=e) (o:=o)
    (a:=f 10) (b:=f 10) (p:=a) (q:=b₀) (u:=z) (w:=w)
    A bounds data.span.nr data.nl data.nm data.nb data.step len sc
  exact fixedTest (contextAt data.active) (decoderGround.map data.active)
    (Directory.filtered data.table data.path) out.1 out.2 ext

theorem insertRule : Insert := by
  intro n Γ f e i x c r l M v b data len A L Z l₀ D M₀ h o a b₀ z w _ _ _ _ _ _ _ _ _ m Δ g ext
  have zero : AddSeed.Pf Γ (numeralF e 0) 0 := by rw [numeralF]; exact data.zero
  exact skipTest (L:=L) A
    (replacement (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D₀:=D) (M₀:=M₀) (h:=h)
      (x:=e) (o:=o) (a:=f 10) (b:=f 10) (p:=a) (q:=b₀) (u:=z) (s:=w)
      (R:=r) (l:=l) (c:=b) (M:=M)) data.nz zero ext

end Vac
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
