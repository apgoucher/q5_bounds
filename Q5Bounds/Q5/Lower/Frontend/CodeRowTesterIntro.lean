import Q5Bounds.Q5.Lower.Frontend.CodeRowTesterLaw

/-! # Introducing the uniform table test

A refutation of the existential statement would force every local
test to fail. The witnesses returned by a successful test are the
five actual parameters of that test, even if the context has grown.
The line scanner refutes simultaneous failure for the given numeral.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.TestLaw
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open MatrixEval (P)
open Prepared (shiftSlots telescope closeBlock)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

variable {n d : Nat} {Γ : List (HF.Formula n)} {p : P}
    {f : Fin 17 → Fin n} {z L Z l D M : Fin n} {a b : HF.Formula n}

private theorem attach (x : AddSeed.Pf Γ a 0) (y : price b ≤ Strong.K → Pf Γ b d)
    (room : price (andF a b) ≤ Strong.K) :
    Pf Γ (andF a b) (d+24) := by
  have r : price b ≤ Strong.K := by rw [price,depth_and] at room; unfold price; omega
  have u : Pf Γ a 0 := x.enlarge (by decide) le_rfl
  exact pad (u.andI (y r) room) (by omega)

private theorem collect (loc : Trail.Local p)
    (r : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4)) (m : AddSeed.Pf Γ (.mem z L) 0)
    (t : Pf Γ ((bad p L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)).imp .bot) 0) :
    Pf Γ (fields p f z L Z l D M) 168 := by
  have h := fieldsDepth (f:=f) (z:=z) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) loc
  have sm : price (fields p f z L Z l D M) ≤ Strong.K := by unfold price Strong.K; omega
  exact attach r.nl (attach r.input (attach r.node (attach r.head
    (attach r.label (attach r.payload (attach m (fun _ => t))))))) sm

private theorem witness (loc : Trail.Local p) (x : Pf Γ (fields p f z L Z l D M) 168) :
    Pf Γ (statement p f z) 228 := by
  let e := shiftSlots n 5
  let q := fields p (e ∘ f) (e z) 4 3 2 1 0
  let r : Fin (n+5) → Fin n := Fin.cases M (Fin.cases D
    (Fin.cases l (Fin.cases Z (Fin.cases L id))))
  have y : Pf Γ (rename r q) 168 := by
    unfold q
    rw [fieldsMap]
    exact x
  have room : price (statement p f z) ≤ Strong.K := by
    have h := statementDepth (f:=f) (z:=z) loc
    unfold price Strong.K
    omega
  have t := closeBlock (r:=n) (m:=5) (u:=q) (f:=r) y room
  rw [show r ∘ e = id from funext (fun _ => rfl), renameId] at t
  exact t

private theorem failure (loc : Trail.Local p)
    (h : Pf Γ ((statement p f z).imp .bot) 0) : FailureAbove p Γ f z := by
  intro m Δ g ext L Z l D M r _ below
  let B := bad p L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))
  let N := B.imp .bot
  have j := Force.addContext Δ N
  have t : Pf (N :: Δ) N 0 := get List.mem_cons_self
  have u := collect (f:=g ∘ f) (l:=l) (Z:=Z) (D:=D) (M:=M) loc
    (r.map j) (AddSeed.extra N below) t
  have y := carry ext h
  rw [rename,statementMap,rename] at y
  have no := ap (extra N y) (witness loc u)
  have b := fieldsDepth (f:=g ∘ f) (z:=g z) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) loc
  have c : depth B ≤ 2^100 := by
    simp only [fields,depth_and,depth,Function.comp_apply] at b
    unfold B
    omega
  apply no.impI.classical.enlarge
  · simp only [N,price,depth]
    unfold Strong.K
    omega
  · decide

theorem intro (ar : Flag.Arithmetic) (loc : Trail.Local p)
    (path : Expand (report p) MatrixEval.reject d) (dh : d ≤ 2^230)
    (hf : Force.extend f seeded Γ) : Pf Γ (law p f) (2^242+1000) := by
  let t := number (0 : Fin (n+1))
  let Δ := t :: Γ.map (rename Fin.succ)
  let b := statement p (Fin.succ ∘ f) 0
  let N := b.imp .bot
  have bind : Force.extend (Fin.succ ∘ f) seeded (N :: Δ) :=
    Force.comp hf (fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h)))
  have m : AddSeed.Pf (N :: Δ) (number 0) 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have no := contradictAbove ar loc path dh bind m
    (failure loc (get (p:=N) List.mem_cons_self))
  have r : depth b ≤ 2^101 := statementDepth loc
  have u : depth t ≤ 1000 := (DecoderLookup.numberDepth ..).le.trans (by decide)
  apply no.impI.classical.impI.allI.enlarge
  · simp only [price,depth,N]
    unfold Strong.K
    omega
  · decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.TestLaw
end
