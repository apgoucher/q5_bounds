import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedSubset
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardBound

/-! # The domain and graph fit in the fifth power of the ordinal

Work with the arguments A,D,g,ℓ,T₁,...,T₅. A is any subset of D.
All entries of a map g from A into ℓ have both coordinates in T₁.
Only the last clause of mapOn is needed to bound the graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Q5Bounds.Theory (transitiveFormula)
open Superhuge (both subset mapOn)
open Measure.Seed.Support (Env recordF)
open Measure.Seed.Support.Pick (covers)
open private Nested.pw Nested.first Nested.step
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedSubset
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x u v z a l g r : Fin n}
namespace Fifth
open Measure (Pr take pad ap specialize)
open Q5Bounds.Frontend.SetProof.Order (closed)
open private Checked.Card.power Checked.Card.includeSub Checked.Card.pairIn
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardBound

private theorem raise (h : Pr Γ (subset u v) d) (m : Pr Γ (.mem x u) e) :
    Pr Γ (.mem x v) (max d e+3) := by
  exact pad (ap (specialize h x (of_decide_eq_true rfl)) m) (by omega)

private theorem row (h : Env Γ) (l₁ : Pr Γ (Nested.pw u v) 0) (l₂ : Pr Γ (Nested.pw v r) 0)
    (ia : Pr Γ (subset a u) 27) (il : Pr Γ (subset l u) 40)
    (occ : Pr Γ (ex (ex (recordF z a l))) 80) : Pr Γ (.mem z r) 612 := by
  let body := recordF z a l
  let Δ := ex body :: Γ.map (rename Fin.succ)
  let Θ := body :: Δ.map (rename Fin.succ)
  have E : Env Θ := (h.next (ex body)).next body
  have lift {P : HF.Formula n} {b : Nat} (p : Pr Γ P b) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) b :=
    Order.AtRank.extra body ((Order.AtRank.extra (ex body) (p.subst Fin.succ)).subst Fin.succ)
  have lo : Pr Θ (Nested.pw u.succ.succ v.succ.succ) 0 := lift l₁
  have hi : Pr Θ (Nested.pw v.succ.succ r.succ.succ) 0 := lift l₂
  have ax : Pr Θ (subset a.succ.succ u.succ.succ) 27 := lift ia
  have ly : Pr Θ (subset l.succ.succ u.succ.succ) 40 := lift il
  have raw : Pr Θ (recordF z a l) 0 := take List.mem_cons_self
  unfold recordF at raw
  have rest := raw.right (of_decide_eq_true rfl)
  have left := raise ax (raw.left (of_decide_eq_true rfl))
  have right := raise ly (rest.left (of_decide_eq_true rfl))
  have result := Checked.Card.pairIn (u:=u.succ.succ) (v:=v.succ.succ) (t:=r.succ.succ)
    E lo hi (pad left (by decide)) (pad right (by decide)) (rest.right (of_decide_eq_true rfl))
  have raw' : Pr Δ (ex body) 0 := take List.mem_cons_self
  have out : Pr Δ (.mem z.succ r.succ) 564 :=
    raw'.exE result (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact occ.exE (q:=.mem z r) out (of_decide_eq_true rfl) (of_decide_eq_true rfl)

def basic : List (HF.Formula 9) :=
  [subset 0 1, rename (two 5 1) covers, transitiveFormula 3,
   Nested.pw 3 4, Nested.pw 4 5, Nested.pw 5 6, Nested.pw 6 7, Nested.pw 7 8]

def more : List (HF.Formula 9) :=
  [mapOn 2 0 3, closed 9 Order.eqRefl,closed 9 Order.eqSymm,closed 9 Order.eqTrans,
    closed 9 Order.eqMem]

theorem sizes : ∀ q ∈ basic, depth q ≤ 2^220 := by
  simp only [basic,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

theorem allSizes : ∀ q ∈ basic ++ more, depth q ≤ 2^220 := by
  intro q h
  rcases List.mem_append.mp h with l|r
  · exact sizes q l
  have t : ∀ p ∈ more, depth p ≤ 2^220 := by
    simp only [more,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    decide +kernel
  exact t q r

private theorem inside : Pr basic (.mem 0 5) 3 := by
  have a : Pr basic (subset 0 1) 0 := take List.mem_cons_self
  have c : Pr basic (.all (.imp (subset 0 2) (.mem 0 6))) 0 := take (.tail _ List.mem_cons_self)
  exact ap (specialize c 0 (by decide +kernel)) a

private theorem start : Pr basic (subset 3 4) 40 :=
  Nested.first (take (List.get_mem basic (2 : Fin 8))) (take (List.get_mem basic (3 : Fin 8)))

private theorem nested :
    Pr basic (subset 5 6) 136 ∧ Pr basic (subset 6 7) 184 ∧ Pr basic (subset 7 8) 232 := by
  have p₁ : Pr basic (Nested.pw 3 4) 0 := take (List.get_mem basic (3 : Fin 8))
  have p₂ : Pr basic (Nested.pw 4 5) 0 := take (List.get_mem basic (4 : Fin 8))
  have p₃ : Pr basic (Nested.pw 5 6) 0 := take (List.get_mem basic (5 : Fin 8))
  have p₄ : Pr basic (Nested.pw 6 7) 0 := take (List.get_mem basic (6 : Fin 8))
  have p₅ : Pr basic (Nested.pw 7 8) 0 := take (List.get_mem basic (7 : Fin 8))
  have a := Nested.step p₁ p₂ start
  have b := Nested.step p₂ p₃ a
  have c := Nested.step p₃ p₄ b
  exact ⟨b,c,Nested.step p₄ p₅ c⟩

theorem boundSet : Pr basic (.mem 0 8) 235 := by
  obtain ⟨a,b,c⟩ := nested
  exact raise c (raise b (raise a inside))

private theorem low : Pr basic (subset 0 4) 27 := by
  have p : Pr basic (Nested.pw 4 5) 0 := take (List.get_mem basic (4 : Fin 8))
  have h : Pr basic (both (.mem 0 5) (subset 0 4)) 2 := specialize p 0 (by decide +kernel)
  exact ap (h.left (by decide +kernel)) inside

theorem boundMap : Pr (basic ++ more) (.mem 2 8) 700 := by
  let Θ := basic ++ more
  have E : Env Θ :=
    ⟨List.mem_append_right _ (List.get_mem more (1 : Fin 5)),
     List.mem_append_right _ (List.get_mem more (2 : Fin 5)),
     List.mem_append_right _ (List.get_mem more (3 : Fin 5)),
     List.mem_append_right _ (List.get_mem more (4 : Fin 5))⟩
  have lift {P : HF.Formula 9} {b : Nat} (h : Pr basic P b) : Pr Θ P b :=
    h.weaken fun _ m => List.mem_append_left _ m
  have fn : Pr Θ (mapOn 2 0 3) 0 := take (List.mem_append_right _ List.mem_cons_self)
  unfold mapOn at fn
  have rows : Pr Θ (.all (.imp (.mem 0 3) (ex (ex (recordF 0 1 4))))) 48 :=
    (fn.right (by decide +kernel)).right (by decide +kernel)
  let hit := HF.Formula.mem (0 : Fin 10) 3
  let Δ := hit :: Θ.map (rename Fin.succ)
  have next {P : HF.Formula 9} {b : Nat} (h : Pr basic P b) :
      Pr Δ (rename Fin.succ P) b := Order.AtRank.extra hit ((lift h).subst Fin.succ)
  have raw : Pr Δ (ex (ex (recordF 0 1 4))) 80 := by
    have atRow := rows.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
    exact pad (ap (Order.AtRank.extra hit atRow) (take (d:=0) List.mem_cons_self)) (by decide)
  have p₂ : Pr basic (Nested.pw 4 5) 0 := take (List.get_mem basic (4 : Fin 8))
  have p₃ : Pr basic (Nested.pw 5 6) 0 := take (List.get_mem basic (5 : Fin 8))
  have p₄ : Pr basic (Nested.pw 6 7) 0 := take (List.get_mem basic (6 : Fin 8))
  have part : Pr Δ (.mem 0 7) 612 :=
    row (u:=5) (v:=6) (r:=7) (a:=1) (l:=4) (z:=0)
      (E.next hit) (next p₂) (next p₃) (next low) (next start) raw
  have sub : Pr Θ (subset 2 6) 618 := part.impI.allI.enlarge (by decide) le_rfl
  have mem := Checked.Card.includeSub (u:=6) (v:=7) (lift p₄) sub
  exact pad (raise (lift nested.2.2) mem) (by decide)

end Fifth
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
