import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReadEntry
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstTables

/-! # Excluding the actual requested substitution row

If the denial is at the formula, the scanner reads tag 1 at (0,x,y).
If the denial is at the vector, it reads tag 4 at (arity,vector,0).
Only the second disjunct needs the literal comparison with 31.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Strong (Pf pad get extra ap)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Row.Rejection.Flag (Register)
open Logic.Special.Counter (Coordinate absent)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {f : Fin 17 → Fin n} {σ : Fin 21 → Fin n} {formula : Bool}
  {c d v x y z R l C M w : Fin n}

private theorem Record.compareTag (u : Record Γ formula f c d v x y z R l C M w)
    (rk : Register check σ 7 (f 5)) :
    Fits Γ (check.view σ (.eq (.var 7) (.lit 31))) (2^231) := by
  intro size
  let K := number (f 5)
  have A := lookupBase.map u.scope
  have j := Force.addContext Γ K
  have nk : AddSeed.Pf (K::Γ) K 512 := AddSeed.get List.mem_cons_self
  have t : Calc.Tree (K::Γ) check.slots σ check.reg (.lit 31) (f 5) 0 :=
    .lit nk (by decide) (AddSeed.extra K (AddSeed.pad u.label (by decide)))
  have ok := Calc.Tree.checkVar (t:=check) (j:=7) (A.map j) rk nk t (by decide) size
  exact pad (ok.inlineProof ((tagNumber A.facts u.label).enlarge (by decide) le_rfl)) (by decide)

private theorem Record.first (u : Record Γ true f c d v x y z R l C M w)
    (rl : Register check σ 2 l) (rc : Register check σ 3 C) (rm : Register check σ 4 M)
    (rx : Register check σ 13 x) (ry : Register check σ 21 y) :
    Fits Γ (check.view σ (absent 1)) (2^233) := by
  let Q := check.view σ (row 1 (.lit 0) (.var 13) (.var 21))
  change Fits Γ (Q.imp .bot) _
  intro size
  obtain ⟨_,_,wid⟩ := u.range
  have i := Force.addContext Γ Q
  have p := wid.map i
  have hit := read (st:=check) (f:=σ) (α:=.lit 0) (β:=.var 13) (γ:=.var 21)
    (j:=1) (lookupBase.map (u.map i).scope) (u.data.map i) (u.map i).succ (by decide) rl rc rm
    (Coordinate.lit (j:=0) (p.span.zero.enlarge (by decide) le_rfl) (by decide))
    (Coordinate.reg rx (by decide)) (Coordinate.reg ry (by decide))
    (AddSeed.pad (u.map i).factor (by decide)) p.span.nz p.span.nx p.span.ny
    (get List.mem_cons_self) (by change depth Q ≤ _; rw [depth] at size; omega)
  apply (ap (extra Q u.denied) hit).impI.enlarge _ (by decide)
  exact max_le le_rfl (by unfold price Strong.K; omega)

private theorem Record.second (u : Record Γ false f c d v x y z R l C M w)
    (rl : Register check σ 2 l) (rc : Register check σ 3 C) (rm : Register check σ 4 M)
    (rd : Register check σ 10 d) (rv : Register check σ 12 v) :
    Fits Γ (check.view σ (.neg (row 4 (.var 10) (.var 12) (.lit 0)))) (2^233) := by
  let Q := check.view σ (row 4 (.var 10) (.var 12) (.lit 0))
  change Fits Γ (Q.imp .bot) _
  intro size
  obtain ⟨_,_,wid⟩ := u.range
  have i := Force.addContext Γ Q
  have p := wid.map i
  have hit := read (st:=check) (f:=σ) (α:=.var 10) (β:=.var 12) (γ:=.lit 0)
    (j:=4) (lookupBase.map (u.map i).scope) (u.data.map i) (u.map i).succ (by decide) rl rc rm
    (Coordinate.reg rd (by decide)) (Coordinate.reg rv (by decide))
    (Coordinate.lit (j:=0) (p.span.zero.enlarge (by decide) le_rfl) (by decide))
    (AddSeed.pad (u.map i).factor (by decide)) p.nd p.nv p.span.nz
    (get List.mem_cons_self) (by change depth Q ≤ _; rw [depth] at size; omega)
  apply (ap (extra Q u.denied) hit).impI.enlarge _ (by decide)
  exact max_le le_rfl (by unfold price Strong.K; omega)

theorem Record.failed (u : Record Γ formula f c d v x y z R l C M w)
    (L Z l₀ D M₀ r : Fin n) :
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
    Fits Γ (check.view σ fails) bound := by
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
  have rl : Register check σ 2 l := ⟨.there (.there .here),rfl,rfl⟩
  have rc : Register check σ 3 C := ⟨.there .here,rfl,rfl⟩
  have rm : Register check σ 4 M := ⟨.here,rfl,rfl⟩
  cases formula
  · have tag := u.compareTag (σ:=σ) ⟨.there (.there (.there (.there (.there (.there
      (.there (.there (.there (.there (.there (.there .here))))))))))),rfl,rfl⟩
    have miss := u.second rl rc rm ⟨.there (.there (.there (.there (.there
      (.there (.there (.there (.there .here)))))))),rfl,rfl⟩
      ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩
    exact (Stage.right (absent 1) (Stage.both tag miss)).pad (by decide)
  have miss := u.first rl rc rm
    ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
    ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩
  exact (Stage.left (.both (.eq (.var 7) (.lit 31))
    (.neg (row 4 (.var 10) (.var 12) (.lit 0)))) miss).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
