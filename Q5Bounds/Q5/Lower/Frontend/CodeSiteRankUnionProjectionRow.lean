import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionProjection

/-! # Construct a singleton-labelled row in the Union stage -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Force (Pf K get pad carry comp)
open Decide
open Atoms.Equation (makeSet)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {α : Fin 19 → Fin n} {θ J x z s : Fin n}

theorem makeRow (a : Stage Γ α x θ J) (lz : Pf Γ (.mem z J) 0) (ls : Pf Γ (.mem s J) 0)
    {q : HF.Formula n} (sq : depth q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ c j, Pf Δ (doubleton (f s) (f s) c) 0 →
        Pf Δ (VonNeumannArithmetic.ordered (f z) c j) 0 →
        Pf Δ (.mem j (f J)) 0 → Pf Δ (rename f q) d) :
    Pf Γ q (d+2^221) := by
  let E := empty (0 : Fin (n+1))
  let C := doubleton s.succ.succ s.succ.succ 0
  let O := VonNeumannArithmetic.ordered z.succ.succ.succ 1 0
  let Δ := E :: Γ.map (rename Fin.succ)
  let Ξ := C :: Δ.map (rename Fin.succ)
  let Λ := O :: Ξ.map (rename Fin.succ)
  let L := HF.Formula.mem 0 J.succ.succ.succ
  have i := Order.added E Γ
  have j := Order.added C Δ
  have k := Order.added O Ξ
  have u := Force.addContext Λ L
  have g := comp (comp i j) k
  have b : Pf Λ (doubleton s.succ.succ.succ s.succ.succ.succ 1) 0 :=
    carry k (get (u:=C) List.mem_cons_self)
  have o : Pf Λ O 0 := get List.mem_cons_self
  have e : Pf Λ (empty 2) 0 := carry (comp j k) (get (u:=E) List.mem_cons_self)
  have lo : Pf Λ L (2^220) :=
    Filter.rowAtLevel (x:=2) (a.low.map g) (Graph.carryPair g a.pair)
      e (pad (carry g lz) (by decide)) (pad (carry g ls) (by decide)) b o
  have result := (go (comp g u) 1 0 (Order.extra L b) (Order.extra L o)
    (get List.mem_cons_self)).inlineProof lo
  have p := (Order.makePairs (Graph.carryPair (comp i j) a.pair) z.succ.succ 0).exE
    (q:=rename Fin.succ (rename Fin.succ q)) (e:=2^220+d)
    (by rw [Line.rename_comp, Line.rename_comp]; exact result)
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename,depth_rename]; exact sq))
  have c := (makeSet (Graph.carryPair i a.pair) s.succ s.succ).exE
    (q:=rename Fin.succ q) p (of_decide_eq_true rfl)
    (Order.room (by rw [depth_rename]; exact sq))
  exact pad (a.zero.exE (q:=q) c (of_decide_eq_true rfl) (Order.room sq)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
