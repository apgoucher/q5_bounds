import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssemble
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagWrite

/-! # The eight witness registers of a generalisation test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower.MatrixEval (P)
open LaverWA0 VonNeumannArithmetic
open AddSeed (Pf pad)
open MP.Witness.Reach (Base)
open Trail.Loaded (loaded)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {L h v c a t y u d j b r s p w : Fin n}

def stage := ((((((((loaded.push 9).push 10).push 11).push 12).push 13).push 14).push 15).push 16)

def pushEight (f : Fin 10 → Fin n) (c t u d j b p w : Fin n) : Fin 18 → Fin n :=
  Fin.cases w (Fin.cases p (Fin.cases b (Fin.cases j
    (Fin.cases d (Fin.cases u (Fin.cases t (Fin.cases c f)))))))

def slots (L Z X l D M i h k v c t u d j b p w : Fin n) : Fin 18 → Fin n :=
  pushEight (pack v k h i M D l L Z X) c t u d j b p w

structure Fields (Γ : List (HF.Formula n)) (h v c a t y u d j b r s p w : Fin n) : Prop where
  header : Parts Γ c a h
  outer : Parts Γ t y a
  body : Parts Γ u d y
  child : Parts Γ j r s
  inner : Parts Γ b p r
  payload : Parts Γ s w v

structure Limits (Γ : List (HF.Formula n)) (L c t u d j b p w : Fin n) : Prop where
  c : Trail.Small Γ L c (2^230)
  t : Trail.Small Γ L t (2^230)
  u : Trail.Small Γ L u (2^230)
  d : Trail.Small Γ L d (2^230)
  j : Trail.Small Γ L j (2^230)
  b : Trail.Small Γ L b (2^230)
  p : Trail.Small Γ L p (2^230)
  w : Trail.Small Γ L w (2^230)

def eight (q : P) :=
  P.ex 9 (.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16 q)))))))

theorem Fields.map (f : Fields Γ h v c a t y u d j b r s p w) (e : Force.extend g Γ Δ) :
    Fields Δ (g h) (g v) (g c) (g a) (g t) (g y) (g u) (g d) (g j) (g b) (g r) (g s) (g p) (g w) :=
  ⟨f.header.map e, f.outer.map e, f.body.map e, f.child.map e, f.inner.map e, f.payload.map e⟩

theorem Fields.limits (f : Fields Γ h v c a t y u d j b r s p w)
    (A : Base Γ) (nl : Pf Γ (number L) 0)
    (nh : Pf Γ (number h) 48) (nv : Pf Γ (number v) 48)
    (hh : Pf Γ (.mem h L) 0) (vv : Pf Γ (.mem v L) 0) :
    Limits Γ L c t u d j b p w := by
  have hd := f.header.below A nl nh hh
  have ot := f.outer.below A nl f.header.right hd.2
  have bd := f.body.below A nl f.outer.right ot.2
  have pl := f.payload.below A nl nv vv
  have ch := f.child.below A nl f.payload.left pl.1
  have inn := f.inner.below A nl f.child.right ch.2
  exact ⟨smallOf A nl f.header.left hd.1 (by decide),
    smallOf A nl f.outer.left ot.1 (by decide),
    smallOf A nl f.body.left bd.1 (by decide),
    smallOf A nl f.body.right bd.2 (by decide),
    smallOf A nl f.child.left ch.1 (by decide),
    smallOf A nl f.inner.left inn.1 (by decide),
    smallOf A nl f.inner.right inn.2 (by decide),
    smallOf A nl f.payload.right pl.2 (by decide)⟩

open Trail (Stage Fits)

theorem eightAt {f : Fin 10 → Fin n} {q : P} {e : Nat}
    (lim : loaded.Limit f L) (z : Limits Γ L c t u d j b p w)
    (body : Fits Γ (stage.view (pushEight f c t u d j b p w) q) e) :
    Fits Γ (loaded.view f (eight q)) (max (2^230) e+480) := by
  have l₁ := lim.push c 9
  have l₂ := l₁.push t 10
  have l₃ := l₂.push u 11
  have l₄ := l₃.push d 12
  have l₅ := l₄.push j 13
  have l₆ := l₅.push b 14
  have l₇ := l₆.push p 15
  have p₈ := Stage.pick (j:=16) (p:=q) l₇ z.w body
  have p₇ := Stage.pick (j:=15) (p:=.ex 16 q) l₆ z.p p₈
  have p₆ := Stage.pick (j:=14) (p:=.ex 15 (.ex 16 q)) l₅ z.b p₇
  have p₅ := Stage.pick (j:=13) (p:=.ex 14 (.ex 15 (.ex 16 q))) l₄ z.j p₆
  have p₄ := Stage.pick (j:=12) (p:=.ex 13 (.ex 14 (.ex 15 (.ex 16 q)))) l₃ z.d p₅
  have p₃ := Stage.pick (j:=11) (p:=.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16 q))))) l₂ z.u p₄
  have p₂ := Stage.pick (j:=10) (p:=.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16 q))))))
    l₁ z.t p₃
  have p₁ := Stage.pick (j:=9) (p:=.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16 q)))))))
    lim z.c p₂
  exact p₁.pad (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
