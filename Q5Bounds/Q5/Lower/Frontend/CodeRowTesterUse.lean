import Q5Bounds.Q5.Lower.Frontend.CodeRowTesterLaw

/-! # Using the saved comparison law

Open the five witnesses at the caller's actual table code. The proof
of the local failure may then use the seven bounds and the complete
decoded line at height zero. All those hypotheses are discharged
together, so their cost is paid once.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open SetArithmetic (rename)
open GraphKit (depth_rename)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open private Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open Prepared (telescope shiftSlots telescopeDepth)
open MatrixEval (P)
open GraphKit (depth depth_and)
open private Line.rename_ex Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace TestLaw
variable {n m d : Nat} {p : P} {Γ : List (HF.Formula n)}
  {f : Fin 17 → Fin n} {z L Z l D M : Fin n}

open private observed observations scanLine from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRefute

private theorem split {u v : HF.Formula n} (a : Pf Γ (andF u v) d)
    (s : depth (andF u v) ≤ 2^100) :
    Pf Γ u (d+24) ∧ Pf Γ v (d+24) ∧ depth v ≤ 2^100 := by
  have small : price (andF u v) ≤ Strong.K := by unfold price Strong.K; omega
  exact ⟨a.left small,a.right small,by rw [depth_and] at s; omega⟩

private theorem read (loc : Trail.Local p) (hf : Force.extend f seeded Γ)
    (a₀ : Pf Γ (fields p f z L Z l D M) 0)
    (fail : FailureAt p Γ f z d) : Pf Γ .bot (d+512) := by
  have s0 := fieldsDepth (f:=f) (z:=z) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) loc
  unfold fields at s0 a₀
  obtain ⟨v1,a1,s1⟩ := split a₀ s0
  obtain ⟨v2,a2,s2⟩ := split a1 s1
  obtain ⟨v3,a3,s3⟩ := split a2 s2
  obtain ⟨v4,a4,s4⟩ := split a3 s3
  obtain ⟨v5,a5,s5⟩ := split a4 s4
  obtain ⟨v6,a6,s6⟩ := split a5 s5
  obtain ⟨v7,a7,s7⟩ := split a6 s6
  let N := (bad p L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)).imp .bot
  let rows : List (HF.Formula n) := [number L, .mem (f 12) L, .mem (f 11) L,
    .mem (f 6) L, .mem (f 5) L, .mem (f 4) L, .mem z L, N]
  let Δ := rows ++ (observed.map (rename f) ++ Γ)
  have row (j : Fin 8) : AddSeed.Pf Δ (rows.get j) 0 :=
    AddSeed.get (List.mem_append_left _ (List.get_mem rows j))
  have h : Force.extend id Γ Δ :=
    fun _ i => List.mem_append_right _ (List.mem_append_right _ (Force.sameContext Γ _ i))
  have e : Force.extend f observed Δ :=
    fun _ i => List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem i))
  have no : Pf Δ N 0 := get (List.mem_append_left _ (List.get_mem rows (7 : Fin 8)))
  have b := fail h L Z l D M ⟨row 0,row 1,row 2,row 3,row 4,row 5⟩ (scanLine.map e) (row 6)
  refine pad ((ap no b).supplyAll (e:=288) le_rfl ?_) (by omega)
  intro u i
  rcases List.mem_append.mp i with hr|hr
  · clear i
    revert u
    simp only [rows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨pad v1 (by decide),
      pad v2 (by decide),
      pad v3 (by decide),
      pad v4 (by decide),
      pad v5 (by decide),
      pad v6 (by decide),
      pad v7 (by decide),pad a7 (by decide)⟩
  rcases List.mem_append.mp hr with k|k
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp k
    exact carry hf (observations q hq)
  exact get k

theorem useAt (loc : Trail.Local p) (hf : Force.extend f seeded Γ)
    (a : Pf Γ (law p f) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (fail : FailureAt p Γ f z d) : Pf Γ .bot (d+4096) := by
  have s : price (law p f) ≤ Strong.K := by
    have := lawDepth (f:=f) loc
    unfold price Strong.K
    omega
  have u := (a.allE z).enlarge (max_le le_rfl s) le_rfl
  rw [rename,Line.rename_number,statementMap] at u
  have h : Pf Γ (statement p f z) 3 := ap u (nz.enlarge (by decide) le_rfl)
  have sm : price (statement p f z)+64 ≤ Strong.K := by
    have := statementDepth (f:=f) (z:=z) loc
    unfold price Strong.K
    omega
  let g := shiftSlots n 5
  let W := fields p (g ∘ f) (g z) 4 3 2 1 0
  have e : Force.extend g Γ (W :: Γ.map (rename g)) := fun _ i => .tail _ (List.mem_map_of_mem i)
  refine pad (Prepared.openBlock (v:=.bot) (m:=5) (u:=W) (e:=d+512) h ?_ sm
    (of_decide_eq_true rfl)) (by omega)
  refine read (f:=g ∘ f) (z:=g z) (L:=4) (Z:=3) (l:=2) (D:=1) (M:=0) loc
    (Force.comp hf e) (get List.mem_cons_self) ?_
  intro k Θ σ j
  exact fail (Force.comp e j)

theorem tester (loc : Trail.Local p) (hf : Force.extend f seeded Γ)
    (a : Pf Γ (law p f) 0) : Tester p Γ f := by
  constructor
  intro m Δ g z d e nz fail
  have b := carry e a
  rw [lawMap] at b
  exact useAt loc (Force.comp hf e) b nz fail

end TestLaw
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
