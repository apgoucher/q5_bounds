import Q5Bounds.Q5.Lower.Frontend.CodePreparedScreen
import Q5Bounds.Q5.Lower.Frontend.CodeExtractReturn
import Q5Bounds.Q5.Lower.Frontend.CodeForceSubstitution

/-! # Reflecting a rejection on a fresh stronger condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Force
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open Search (destination someNat bothNat checked matrix)
open private Line.rename_number Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Search.checkMap Search.firstNames from Q5Bounds.Q5.Lower.Frontend.CodeExtractReturn
open private Search.moveBoth Search.movePoint Search.underTwo
  from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchRename
open private Search.bindAt from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchSlots
open private Search.mapImp from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchOutput

variable {n : Nat} {Γ : List (HF.Formula n)} {σ : Fin 4 → Fin n}
    {x p : Fin n} {u : HF.Formula 3}

attribute [local irreducible] Force.tr

private theorem second {y b : Fin n}
    (o : Force.Preorder Γ (destination σ)) (l : Laws Γ (destination σ))
    (e : Congruence Γ (destination σ)) (a : Decisions Γ (destination σ))
    (small : depth u ≤ 2^244) (nb : Pf Γ (number b) T)
    (cy : Pf Γ (checkAt y b) T) (cx : Pf Γ (checkAt x (σ 3)) T)
    (ny : Pf Γ (named (destination σ) y) T) (nx : Pf Γ (named (destination σ) x) T)
    (v : Pf Γ (valid (destination σ) p) T)
    (h : Pf Γ (tr (destination σ) p (Fin.cases y (fun _ => x)) (@someNat 2 u)) (2^252)) :
    Pf Γ (rename σ (bothNat (checked u))) (2^252+544) := by
  generalize he : (Fin.cases y (fun _ => x) : Fin 2 → Fin n) = τ at h
  have h0 : y = τ 0 := by rw [← he]; rfl
  have h1 : x = τ 1 := by rw [← he]; rfl
  rw [h0] at cy ny
  rw [h1] at cx nx
  exact Search.decideLast (Γ:=Γ) (u:=u) (σ:=σ) (τ:=τ) (b:=b) (q:=p)
    o l e a small nb cy cx ny nx v h

private theorem decidePair
    (o : Force.Preorder Γ (destination σ)) (l : Laws Γ (destination σ))
    (e : Congruence Γ (destination σ)) (a : Decisions Γ (destination σ))
    (sa : depth (someNat u) ≤ 2^244) (sb : depth u ≤ 2^244)
    (v : Pf Γ (valid (destination σ) p) T)
    (xname : Pf Γ (named (destination σ) x) T) (cx : Pf Γ (checkAt x (σ 3)) T)
    (h : Pf Γ (tr (destination σ) p (fun _ => x) (bothNat u)) T) :
    Pf Γ (rename σ (bothNat (checked u))) (2^252+800) := by
  refine pad (d:=max (max T (2^252+544)) (2^248) + 256) ?_ (by decide)
  have step := decideSomeNat (r:=1) (n:=n) (u:=@someNat 2 u) (σ:=fun _ => x)
    (w:=destination σ) (p:=p) (Γ:=Γ) (goal:=rename σ (bothNat (checked u)))
    (d:=2^252+544) (e:=T) o l e a v (Search.firstNames xname) sa (Search.packageRoom σ sb) h
  apply step
  intro m Δ f i b y q nb cy ny valid hit
  rw [Line.rename_comp]
  exact second (Γ:=Δ) (u:=u) (σ:=f ∘ σ) (b:=b) (p:=q) (y:=y) (x:=f x)
    (o.map i) (l.map i) (e.map i) (a.map i) sb nb cy (Search.checkMap i cx)
    ny (carry i xname) valid hit

private theorem atThree {a : HF.Formula 4}
    (sm : depth a ≤ 2^253)
    (h : Pf Γ (rename (fun _ => σ 3) (.all (.all (.all a)))) T) :
    Pf Γ (rename σ a) (T+6) := by
  have e : Fin.cases (σ 0) (Fin.cases (σ 1) (Fin.cases (σ 2) (fun _ => σ 3))) = σ := by
    funext j
    repeat' first | rfl | exact Fin.elim0 j | refine Fin.cases ?_ ?_ j <;> clear j <;> try intro j
  have t := Search.bindAt (Search.bindAt (Search.bindAt h (σ 2)) (σ 1)) (σ 0)
  rw [e] at t
  exact t.enlarge (by simp only [price,depth,K]; omega) le_rfl

private theorem testPoint
    (o : Pf Γ (siteAt (destination σ)) T) (z : Pf Γ (number (σ 3)) T)
    (h : Pf Γ (rename σ (Search.reflectBody u)) (T+6)) :
    Pf Γ (rename σ (Search.pointwise (checked u) (rename (three 0 1 5) u))) (2^252+800) := by
  simp only [Search.reflectBody,Search.mapImp,Line.rename_comp,Line.rename_number,
    SetArithmetic.three_map] at h
  exact pad (ap (ap h o) z) (by decide)

private theorem moveRight (σ : Fin 4 → Fin n) (u : HF.Formula 3) :
    rename σ (bothNat (rename (three 0 1 5) u)) = rename (fun _ => σ 3) (bothNat u) := by
  rw [Search.moveBoth,Line.rename_comp,Search.moveBoth]
  apply congrArg bothNat
  apply congrArg (fun ρ => rename ρ u)
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

private theorem reflect
    (sm : depth u ≤ 2^250)
    (law : Pf Γ (rename σ (Search.pointwise (checked u) (rename (three 0 1 5) u))) (2^252+800))
    (src : Pf Γ (rename σ (bothNat (checked u))) (2^252+800)) :
    Pf Γ (rename (fun _ => σ 3) (bothNat u)) (2^252+1067) := by
  rw [← moveRight σ]
  rw [Search.moveBoth] at src ⊢
  rw [Search.movePoint] at law
  apply Search.mapBoth law src
  · rw [← Search.moveBoth,price,depth_rename]
    exact Search.checkedPrice sm
  · rw [← Search.moveBoth,moveRight,price,depth_rename]
    exact Search.matrixPrice sm

/-- The two witness decisions are local. The pointwise rejection
implication is used only after both arguments have been decided. -/
theorem returnAt {w : Site n} {z : Fin n}
    (o : Force.Preorder Γ w) (L : Foundation.Data Γ w) (a : Decisions Γ w)
    (site : Pf Γ (siteAt w) T) (nz : Pf Γ (number z) T)
    (v : Pf Γ (valid w p) T) (nx : Pf Γ (named w x) T) (cx : Pf Γ (checkAt x z) T)
    (r : Pf Γ (rename (fun _ => z) (Search.reflectF MatrixEval.reject)) T)
    (h : Pf Γ (tr w p (fun _ => x) (Line.searchF MatrixEval.reject)) T) :
    Pf Γ (rename (fun _ => z) (Line.searchF MatrixEval.reject)) (2^252+4000) := by
  let args : Fin 4 → Fin n :=
    Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names (fun _ => z)))
  have sa := (Nat.le_add_right _ 2048).trans RejectSize.first
  have sb := (Nat.le_add_right _ 2048).trans RejectSize.last
  rw [RejectSize.searchEq] at h ⊢
  have src := decidePair (σ:=args) (x:=x) (p:=p) o L.order L.congruence a sa sb v nx cx h
  have sm : depth (matrix MatrixEval.reject) ≤ 2^250 := sb.trans (by decide)
  have law := atThree (σ:=args) (Search.reflectDepth sm) r
  exact pad (reflect (σ:=args) sm (testPoint (σ:=args) site nz law) src) (by decide)

open private point fiveFields from Q5Bounds.Q5.Lower.Frontend.CodePrepared
open private bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

private theorem numericInput {z : Fin n}
    (a : Pf Γ (rename (fun _ => z) Line.acceptable) 0) : Pf Γ (number z) T := by
  have sm := Line.acceptable_depth245
  have room : price (rename (fun _ => z) Line.acceptable) ≤ K := by
    rw [price,depth_rename]
    unfold K
    omega
  rw [Line.acceptable,Line.rename_and] at a room
  have h := a.left room
  rw [Line.rename_number] at h
  exact pad h (by decide)

private theorem back {w : Site n} {z : Fin n}
    (o : Force.Preorder Γ w) (L : Foundation.Data Γ w) (a : Decisions Γ w)
    (site : Pf Γ (siteAt w) T) (nz : Pf Γ (number z) T)
    (nx : Pf Γ (named w x) T) (cx : Pf Γ (checkAt x z) T)
    (r : Pf Γ (rename (fun _ => z) (Search.reflectF MatrixEval.reject)) T) :
    Pf (denialScope Γ w p x) (rename (fun _ => z.succ)
      (Line.searchF MatrixEval.reject)) (2^252+4000) := by
  have i := intoBelow Γ w p (fun _ => x) (Line.searchF MatrixEval.reject)
  have q := topValid Γ w p (fun _ => x) (Line.searchF MatrixEval.reject)
  have hit := topForced Γ w p (fun _ => x) (Line.searchF MatrixEval.reject)
  have ord := carry i site
  rw [siteAt,Line.rename_comp,SetArithmetic.three_map] at ord
  have num := carry i nz
  rw [Line.rename_number] at num
  have rule := carry i r
  rw [Line.rename_comp] at rule
  exact returnAt (p:=0) (w:=w.map Fin.succ) (z:=z.succ) (x:=x.succ)
    (o.map i) (L.map i) (a.map i) ord num q (carry i nx) (Search.checkMap i cx) rule hit

variable {Ω : List (HF.Formula 1)} {R : HF.Formula 6}

/-- It remains to prove that the canonical name denotes a number.
The rejection search needs only the same decisions as positive readout
and the pointwise reflection rule for the rejection matrix. -/
theorem screenAt
    (o : Force.Preorder (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (L : Foundation.Data (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (a : Decisions (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (sm : depth R ≤ 2^252)
    (rejection : Search.reflectF MatrixEval.reject ∈ Ω)
    (live : Pf (localAt Ω R) (tr location 0 checkSlots (number (0 : Fin 1))) (2^252)) :
    Pf (localAt Ω R) (tr location 0 checkSlots Line.acceptable) floorHeight := by
  have j : Force.extend point (Prepare.site :: raised Ω) (localAt Ω R) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact List.mem_cons_self
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
      have eq : point ∘ (fun _ : Fin 1 => Fin.last 11) = shiftSlots 1 5 :=
        funext (Fin.cases rfl fun i => i.elim0)
      rw [Line.rename_comp,eq]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ hb)))
  have provide {u : HF.Formula 1} (h : u ∈ Line.acceptable :: Ω) :
      Pf (localAt Ω R) (rename (fun _ => 5) u) 0 := by
    rw [show (fun _ : Fin 1 => (5 : Fin 6)) = shiftSlots 1 5
      from funext (Fin.cases rfl fun i => i.elim0)]
    exact get (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have b := provide List.mem_cons_self
  have f := fiveFields (Γ:=localAt Ω R) (bearingSize sm) (.tail _ List.mem_cons_self)
  have h : Foundation.Data (localAt Ω R) location := L.map j
  have r := provide (.tail _ rejection)
  exact screened (p:=0) (w:=location) (z:=5) (x:=4) h.order f.2.2.1 live
    (pad b (Nat.zero_le _)) (back (w:=location) (p:=0) (z:=5) (x:=4)
      (o.map j) h (a.map j) f.1 (numericInput b) f.2.2.2.1 f.2.1 (pad r (Nat.zero_le _)))

end Q5Bounds.Frontend.SetProof.Prepared
end
