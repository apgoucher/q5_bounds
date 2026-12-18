import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartialBase

/-! # Appending the next obligation to a finite block of children

At a successor, membership in the new prefix is an old membership or
equality with the previous bound. In the second branch substitute in
the entire child formula, so the stack witness remains the same.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra fit room)
open Row.Rejection.Trail (Fits done)
open Rest (child childSize childrenSize childMap)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W y a i j b u r A B C : Fin n} {Q : HF.Formula n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {many : Bool}

open private Row.Rejection.Trail.casesOr from Q5Bounds.Q5.Lower.Frontend.CodeRowTrailMax

attribute [local irreducible] combined Rest.rest

private theorem substChild (E : Order.EqEnv Γ)
    (eq : Pf Γ (.eq r i) 0) (p : Pf Γ (child W y a i b) d) :
    Pf Γ (child W y a r b) (d+3000) := by
  let s := Source.Forcing.Decoder.four W y a b
  have agree : Order.AtRank.Agree K Γ (Fin.cases i s) (Fin.cases r s) 5 := by
    refine Fin.cases ?_ ?_
    · exact ⟨Order.AtRank.symm (by decide) E eq,pad eq (by decide)⟩
    · intro k
      have self := pad (Order.AtRank.refl (k:=K) (by decide) E (s k)) (by decide : 2 ≤ 5)
      exact ⟨self,self⟩
  have size := childSize (1 : Fin 5) 2 3 0 4
  have move := Order.AtRank.congr E (child (1 : Fin 5) 2 3 0 4)
    (by unfold K;omega) _ _ agree (by decide)
  rw [childMap,childMap] at move
  exact pad (ap move p) (by omega)

private theorem member (E : Order.EqEnv Γ)
    (succ : AddSeed.Pf Γ (successor i j) 24)
    (prev : Pf Γ (Rest.children true W y a i b) d)
    (last : Pf Γ (child W y a i b) d) (nr : Pf Γ (number r) 0)
    (now : Pf Γ (.mem r j) 0) : Pf Γ (child W y a r b) (d+3100) := by
  have sm := childrenSize true W y a i b
  have old : Pf Γ ((HF.Formula.mem r i).imp (child W y a r b)) (d+3) := by
    have t := (prev.allE r).enlarge (max_le le_rfl (fit (sm.trans (by decide)))) le_rfl
    rw [rename,Line.rename_number,rename,rename,childMap] at t
    exact ap t nr
  let H := HF.Formula.mem r i
  let J := HF.Formula.eq r i
  have test := (AddAdvance.successorTest (AddSeed.pad succ (by decide)) r).1
  have cases := ap (test.enlarge (show AddSeed.K ≤ K by decide) le_rfl) now
  have l := ap (extra H old) (get (d:=0) List.mem_cons_self)
  have h := substChild (r:=r) (E.push J) (get List.mem_cons_self) (extra J last)
  exact pad (Row.Rejection.Trail.casesOr cases (pad l (by omega : d+4 ≤ d+3000)) h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((childSize ..).trans (by decide))) (by omega)

private theorem appendAt (E : Order.EqEnv Γ) (succ : AddSeed.Pf Γ (successor i j) 24)
    (prev : Pf Γ (Rest.children true W y a i b) d) (last : Pf Γ (child W y a i b) d) :
    Pf Γ (Rest.children true W y a j b) (d+3200) := by
  let N := number (0 : Fin (n+1))
  let H := HF.Formula.mem (0 : Fin (n+1)) j.succ
  have ext := Force.comp (Strong.bind Γ N) (Force.addContext _ H)
  have p := carry ext (show Pf Γ (result true W y a i b) d from prev)
  have q := carry ext last
  rw [resultMap] at p
  rw [childMap] at q
  have t := member (W:=W.succ) (y:=y.succ) (a:=a.succ) (b:=b.succ) (r:=0)
    ((E.next N).push H) (DecoderArithmetic.Values.succMap ext succ) p q
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((done t).imp.imp.all ((childrenSize true W y a j b).trans (by decide))) (by omega)

private theorem appendMerged (E : Order.EqEnv Γ) (succ : AddSeed.Pf Γ (successor i j) 24)
    (m : Union Γ A B C)
    (prev : Pf Γ (result true A y a i b) 0) (last : Pf Γ (result false B y a i b) 0) :
    Pf Γ (result true C y a j b) 30000 := by
  have size := childrenSize true A y a i b
  have sm := childSize B y a i b
  have p := (Change.children true).move m.left prev (size.trans (by decide))
    ((childrenSize ..).trans (by decide))
  have q := Change.child.move m.right last (sm.trans (by decide)) ((childSize ..).trans (by decide))
  exact pad (appendAt (d:=25000) E succ (pad p (by omega)) (pad q (by omega))) (by decide)

/-- Union is constructed in the context containing both of the actual
tables. Each side supplies a proof of the same positive child predicate. -/
theorem append (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (succ : AddSeed.Pf Γ (successor i j) 24)
    (prev : Pf Γ (packet true y a i b) d) (last : Pf Γ (packet false y a i b) e) :
    Pf Γ (packet true y a j b) (max (max d e) (2^225)+5000) := by
  have sz := packetSize true y a j b
  refine pad (unpack (e:=max e (2^225)+3000) (Q:=packet true y a j b)
    prev (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f p A fa va oa
  rw [packetMap]
  have q := carry p last
  rw [packetMap] at q
  refine pad (unpack (e:=2^225+1000) (Q:=packet true (f y) (f a) (f j) (f b))
    q ((packetSize ..).trans (by decide)) ?_) (by omega)
  intro k Θ g t B fb vb ob
  rw [packetMap]
  have gp := Force.comp p t
  have ft := carry t fa
  have vt := carry t va
  have ot := carry t oa
  rw [renameFinite] at ft
  rw [renameAccepts] at vt
  rw [resultMap] at ot
  let H := h.map gp
  refine pad (withMerge (e:=30060) H paid ft fb vt vb ((packetSize ..).trans (by decide)) ?_)
    (by decide)
  intro r Ξ w ext C join fc vc
  rw [packetMap]
  have a₀ := carry ext ot
  have b₀ := carry ext ob
  rw [resultMap] at a₀ b₀
  have u := appendMerged (H.basis.map ext).facts.data.basis.env.toEqEnv
    (DecoderArithmetic.Values.succMap (Force.comp gp ext) succ) join a₀ b₀
  exact pack fc vc u

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
end
