import Q5Bounds.Q5.Lower.Frontend.CodeFamilySite

/-! # The family and the order at the same height

When restricting a condition to a regular initial segment we need
both the edge relation and the availability of intermediate regular
heads at the very height that bounds the names. The continuation
below keeps that height fixed through all eleven eliminations. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilySite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open GraphKit.Orders (regularF carrierF)
open Force (Pf K Site get ap pad carry comp progressSite)
open Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_comp Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {κ L W t M : Fin n} {q : HF.Formula n}

private def AtHeight (Γ : List (HF.Formula n)) (w : Site n) (t : Fin n)
    (q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ W κ L M, Data Δ (w.map f) W κ L (f t) M → Pf Δ (rename f q) d

private theorem AtHeight.map (h : AtHeight Γ w t q d) (i : Force.extend f Γ Δ) :
    AtHeight Δ (w.map f) (f t) (rename f q) d := by
  intro l Θ g j W κ L M a
  rw [Line.rename_comp]
  exact h (comp i j) W κ L M a

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

/-- Supply the six derived fields simultaneously to the short hypotheses
of the rank calculations. Only the maximum of their heights is charged. -/
private theorem Basis.runAt (h : Basis Γ w κ L t) (l : Pf Γ (level t M) 0)
    (i : Pf Γ (.mem W κ) 24) (num : Pf Γ (numbers W) 24)
    (body : AtHeight Γ w t q d) : Pf Γ q (8192+d) := by
  let A := regularF κ :: level κ L :: regularF t :: HF.Formula.mem κ t ::
    Order.describes carrierF w.carrier t :: rename (two w.names t) GraphKit.NameTests.nameSet :: Γ
  have incl : ∀ u ∈ Γ, u ∈ A := fun _ r => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ r)))))
  have j := Atoms.EqLogic.keep incl
  have k := h.ground.map j
  have data : Data A w W κ L t M := {
    low := ⟨k,get List.mem_cons_self,get (.tail _ List.mem_cons_self)⟩
    high := ⟨k,get (.tail _ (.tail _ List.mem_cons_self)),pad (l.weaken incl) (by decide)⟩
    small := i.weaken incl
    rise := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    nums := pad (num.weaken incl) (by decide)
    carrier := get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    names := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))) }
  have r := body j W κ L M data
  rw [renameId] at r
  apply r.supplyAll le_rfl
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.regular
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.levelAt
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.last
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.rise
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.carrier
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.names
  exact get hu

private theorem Basis.setsAt (h : Basis Γ w κ L t) (low : Pf Γ (above κ) 8192)
    (high : Pf Γ (ex (level t.succ 0)) 8192) (sm : price q + 64 ≤ K)
    (body : AtHeight Γ w t q d) : Pf Γ q (8192+d+96) := by
  let p := andF (.mem 0 κ.succ) (numbers 0)
  let q' := rename Fin.succ q
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=p)
  let A := p :: Γ.map (rename Fin.succ)
  let r := level t.succ.succ 0
  have j := Atoms.Mem.bind (Γ:=A) (a:=r)
  have cap : price (above κ) + 64 ≤ K := by
    have b := numbersDepth (0 : Fin (n+1))
    rw [price,above,depth_ex,depth_and,depth]
    unfold K
    omega
  have a : Pf A p 0 := get List.mem_cons_self
  have b : price p ≤ K := by
    rw [price,above,depth_ex] at cap
    unfold p price
    omega
  have u := ((h.map i).map j).runAt (M:=0) (W:=1) (get List.mem_cons_self)
    (carry j (a.left b)) (carryNumbers j (a.right b)) (AtHeight.map (AtHeight.map body i) j)
  have v := carry i high
  rw [Line.rename_ex,renLevel] at v
  have g : price (ex r) + 64 ≤ K := by
    have b := levelDepth t.succ.succ 0
    rw [price,depth_ex]
    unfold r K
    omega
  have size : price q' + 64 ≤ K := by
    unfold q'
    rw [price,depth_rename]
    exact sm
  have e := v.exE (q:=q') u g size
  exact pad (low.exE (q:=q) e cap sm) (by omega)

open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Theory (ordinalFormula)
open private Given Given.mk Given.pf Given.size Given.left Given.right Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

open private omegaField from Q5Bounds.Q5.Lower.Frontend.CodeFamilySiteGraph
private theorem Head.graphAt {a : Fin 8 → Fin n} (h : Head Γ w t)
    (r : Pf Γ (link a t) 0) (size : depth (link a t) ≤ 710)
    (sm : price q + 64 ≤ K) (body : AtHeight Γ w t q d) : Pf Γ q (8192+d+96) := by
  have root := Given.mk r size
  have eq : Pf Γ (.eq (a 6) t) 24 := Given.pf (Given.left root)
  have g := Given.right root
  have k := Given.left (Given.split (Given.left (Given.split g)))
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at k
  have st : Pf Γ (rename (fun _ => a 1) GraphKit.stage) 5000 :=
    pad (Given.pf (Given.left (Given.split k))) (by decide)
  have reg : Pf Γ (regularF (a 1)) 8192 :=
    pad (Given.pf (Given.left (Given.split (Given.right (Given.split k))))) (by decide)
  have hi := ap (h.ground.equality.lastRegular t) h.height
  have shown := Hit.mk hi (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at shown
  have ord : Pf Γ (ordinalFormula t) 4507 := shown.left.pf
  have tail := Given.right (Given.split g)
  have c := Given.left (Given.split tail)
  have c₂ := Given.right (Given.split c)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  have tr {x y : Fin 8} {i j : Nat} (q : Pf Γ (.mem (a y) t) i)
      (l : Given Γ (rename a (.mem x y)) j) := trans ord q (Given.pf l)
  have vb : Pf Γ (.mem (a 5) (a 6)) 168 := Given.pf (Given.right (Given.split c₄))
  have v₅ := ap (h.ground.equality.mem (h.ground.equality.refl (a 5)) eq) vb
  have v₄ := tr (y:=5) v₅ (Given.left (Given.split c₄))
  have v₃ := tr v₄ (Given.left (Given.split c₃))
  have v₂ := tr v₃ (Given.left (Given.split c₂))
  have v₁ := tr v₂ (Given.left (Given.split c))
  have upper := NameLevel.ofStage st (pad ord (by decide)) (pad v₁ (by decide))
  have fixed := Given.right (Given.split (Given.right (Given.split tail)))
  have lev := Given.pf (Given.left (Given.split (Given.left (Given.split fixed))))
  rw [Line.rename_comp,SetArithmetic.two_map] at lev
  have nums := Given.pf (Given.left (Given.split (Given.right (Given.split fixed))))
  rw [omegaField] at nums
  have b : Basis Γ w (a 1) (a 7) t :=
    ⟨h.ground,reg,pad lev (by decide),pad hi (by decide),pad v₁ (by decide),
      pad h.carrier (by decide),pad h.names (by decide)⟩
  exact b.setsAt (pad nums (by decide)) (pad upper.pf (by decide)) sm body

open Prepared (telescope telescopeDepth shiftSlots openBlock)
open private NameChild.stage NameChild.stageDepth NameChild.shape
  from Q5Bounds.Q5.Lower.Frontend.CodeNameChildSite
open private Order.split from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderSite

open private slots heightShape from Q5Bounds.Q5.Lower.Frontend.CodeFamilySite
private theorem Head.runAt (h : Head Γ w t) (sm : price q + 64 ≤ K)
    (body : AtHeight Γ w t q d) : Pf Γ q (8192+d+483) := by
  let s := shiftSlots n 8
  let p := link (slots n) (s t)
  have b : depth (Order.atHeight t) ≤ 710 := by
    rw [Order.atHeight,depth_rename]
    exact Order.lastDepth
  have a := h.height
  rw [heightShape] at a b
  have cap : price (telescope n 8 p) + 64 ≤ K := by
    unfold p s price K
    omega
  rw [telescopeDepth] at b
  have low : depth p ≤ 710 := by unfold p s; omega
  have i : Force.extend s Γ (p :: Γ.map (rename s)) :=
    fun _ u => .tail _ (List.mem_map_of_mem u)
  have sm' : price (rename s q) + 64 ≤ K := by rw [price,depth_rename]; exact sm
  have e := (h.map i).graphAt (a:=slots n) (get List.mem_cons_self) low sm' (body.map i)
  exact pad (openBlock (m:=8) (u:=p) (v:=q) a e cap sm) (by omega)

open Source.Forcing.Realize (cofinalHeads)

def Framed (Γ : List (HF.Formula n)) (w : Site n) (q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ W κ L b M, Data Δ (w.map f) W κ L b M →
      Order.Frame Δ b (f w.carrier) (f w.order) →
      Pf Δ (rename (fun _ => b) cofinalHeads) 48 → Pf Δ (rename f q) d

/-- Eliminate the entire order and graph scope for a goal in the original slots. -/
theorem withFrame (k : Ground Γ) (h : Pf Γ (Prepared.siteAt w) 0)
    (sm : price q + 64 ≤ K) (body : Framed Γ w q d) : Pf Γ q (8192+d+531) := by
  rw [NameChild.shape] at h
  have r := NameChild.stageDepth w
  have cap : price (ex (NameChild.stage w)) + 64 ≤ K := by
    unfold price K
    omega
  rw [depth_ex] at r
  let A := NameChild.stage w
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=A)
  have a : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  obtain ⟨last,u,c⟩ := Order.split a ((Nat.le_add_right _ 3).trans r)
  obtain ⟨co,u,c⟩ := Order.split u c
  obtain ⟨car,u,c⟩ := Order.split u c
  obtain ⟨edges,names,_⟩ := Order.split u c
  have head : Head (A :: Γ.map (rename Fin.succ)) (w.map Fin.succ) 0 :=
    ⟨k.map i,last,car,names⟩
  have sm' : price (rename Fin.succ q) + 64 ≤ K := by rw [price,depth_rename]; exact sm
  have frame : Order.Frame (A :: Γ.map (rename Fin.succ)) 0 w.carrier.succ w.order.succ :=
    ⟨pad last (by decide),pad car (by decide),pad edges (by decide)⟩
  apply pad (h.exE (q:=q) (head.runAt (d:=d) sm' ?_) cap sm) (by omega)
  intro l Θ g j W κ L M a
  have hc := carry j co
  rw [Line.rename_comp] at hc
  rw [Line.rename_comp]
  exact body (comp i j) W κ L (g 0) M a (frame.map j) hc

end Q5Bounds.Frontend.SetProof.Decide.FamilySite
end
