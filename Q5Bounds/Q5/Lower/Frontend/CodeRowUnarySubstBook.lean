import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstRules
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableFrame

/-! # Using a compressed substitution table under scanner binders

The assignment still identifies the table in the decoded line. All
arithmetic and semantic reads refer to that assignment, including in
the body of a guard with extra hypotheses.
-/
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

abbrev entry (ρ : Fin 17 → Fin n) (N V : Fin n) (j : Nat) (z a b : Fin n) :=
  field j (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N V z a b

structure Book (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (ρ : Fin 17 → Fin n) (N V L R : Fin n) : Prop where
  scope : Force.extend ρ seeded Γ
  paid : Logic.Paid Γ additional
  radius : Tree Γ t.slots f t.reg (.var 14) R 3
  table : ∃ l M C w, Output Γ t f L R l M C w ∧
    Compressed Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N V l M w

theorem Book.map (q : Book Γ t f ρ N V L R) (i : Force.extend g Γ Δ) :
    Book Δ t (g ∘ f) (g ∘ ρ) (g N) (g V) (g L) (g R) := by
  obtain ⟨l,M,C,w,out,data⟩ := q.table
  exact ⟨Force.comp q.scope i,q.paid.map i,q.radius.map i,
    g l,g M,g C,g w,out.map i,data.map i⟩

theorem Book.base (q : Book Γ t f ρ N V L R) : MP.Witness.Reach.Base Γ :=
  lookupBase.map q.scope

private theorem issue (scope : Force.extend ρ seeded Γ)
    (data : Compressed Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N V l M v)
    (hj : j ≤ 4) (proof : Pf Γ (entry ρ N V j z a b) d) (h : Fin n) :
    Issue Γ j z a b h l M v (max d (2^225)+3600) := by
  intro m Θ g ext idx v y s u B addr md il
  have p := carry ext proof
  rw [entry,fieldMap] at p
  exact (data.map ext).write hj addr ((contextAt scope).map ext) md il p

theorem Book.hit (q : Book Γ t f ρ N V L R) (hj : j ≤ 1)
    (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (left : Tree Γ t.slots f t.reg α a 3) (right : Tree Γ t.slots f t.reg β b 3)
    (fa : avoids 11 α) (fb : avoids 11 β)
    (proof : Pf Γ (entry ρ N V j z a b) d) :
    Fits Γ (t.view f (Stage.Clause.hit j α β))
      (max d (2^231)+2^224+2^220+13000) := by
  intro sz
  obtain ⟨l,M,C,w,out,data⟩ := q.table
  refine pad (chooseLabel (j:=j)
    (d:=max (max d (2^225)+3600) (2^231)+2^224+2^220) out.A (by omega) sz ?_) (by omega)
  intro u Δ g e h nh label
  have p := carry e proof
  rw [entry,fieldMap] at p
  have fwd := (out.map e).hit (j:=j) (by omega)
    (AddSeed.pad nh (by decide)) (AddSeed.pad label (by decide))
    (pos.map e) (left.map e) (right.map e) fa fb (q.radius.map e)
    (issue (Force.comp q.scope e) (data.map e) (by omega : j ≤ 4) p h)
  rw [Stage.view,Line.rename_comp]
  exact fwd (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

theorem Book.write (q : Book Γ t f ρ N V L R) (hj : j ≤ 4)
    (p₁ : Field Γ t f R α z) (p₂ : Field Γ t f R β a) (p₃ : Field Γ t f R γ b)
    (proof : Pf Γ (entry ρ N V j z a b) d) :
    Fits Γ (t.view f (row j α β γ)) (max d (2^231+2^225)+2^224+40000) := by
  intro sz
  obtain ⟨l,M,C,w,out,data⟩ := q.table
  refine pad (chooseLabel (j:=j)
    (d:=max (max (2^231+2^225) (max d (2^225)+3600)) (2^230+2^226) + 2^224 + 17000)
    out.A (by omega) sz ?_) (by omega)
  intro u Δ g e h nh label
  have p := carry e proof
  rw [entry,fieldMap] at p
  have fwd := (out.map e).write (j:=j) (by omega)
    (AddSeed.pad nh (by decide)) (AddSeed.pad label (by decide))
    (p₁.tree.map e) (p₂.tree.map e) (p₃.tree.map e) p₁.free p₂.free p₃.free
    (carry e p₁.below) (carry e p₂.below) (carry e p₃.below)
    (issue (Force.comp q.scope e) (data.map e) hj p h)
  rw [Stage.view,Line.rename_comp]
  exact fwd (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

theorem Book.premise (q : Book Γ t f ρ N V L R) (hj : j ≤ 4)
    (dz : Coordinate Γ t f α z) (da : Coordinate Γ t f β a) (db : Coordinate Γ t f γ b)
    (nz : AddSeed.Pf Γ (number z) 512) (na : AddSeed.Pf Γ (number a) 512)
    (nb : AddSeed.Pf Γ (number b) 512)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (entry ρ N V j z a b) 0 → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f (.imp (row j α β γ) p)) (max d (2^232+30000)+6) := by
  obtain ⟨l,M,C,w,out,data⟩ := q.table
  let H := t.view f (row j α β γ)
  let D := entry ρ N V j z a b
  let e := Force.addContext Γ H
  change Fits Γ (H.imp (t.view f p)) _
  intro size
  have hs := size
  rw [depth] at hs
  have low := read (st:=t) (f:=f) (out.A.map e) (data.map e)
    (DecoderArithmetic.Values.succMap e out.succ) hj out.len out.val out.factor
    (shiftCoord (g:=id) dz e) (shiftCoord (g:=id) da e) (shiftCoord (g:=id) db e)
    (AddSeed.extra H out.nfactor) (AddSeed.extra H nz) (AddSeed.extra H na) (AddSeed.extra H nb)
    (get List.mem_cons_self) (by change depth H ≤ _; omega)
  have hd : depth D ≤ 196 := fieldBound ..
  have act := (body (Force.addContext Γ D) (get List.mem_cons_self)).imp
    (by rw [depth]; omega)
  exact (ap (extra H act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
