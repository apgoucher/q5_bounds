import Q5Bounds.Q5.Lower.GraphSetup
import Q5Bounds.Q5.Lower.GraphGuards

/-! # The elementary graph data of the finite setup

There is one key for the three displayed edges, totality and fixedness.
The totality witness is chosen at the invocation, after the caller has
supplied the raw object and its smallness receipt.
-/

namespace Q5Bounds.Q5.Lower.GraphSetup
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive MoveLive.Source
open MoveEntryOwner (Tuple Obj Value Within rename)
open MovePullFunding (Base)
open MoveLiveNest (IsSmallAt guardAt small_iff)
open MoveGraphRadiusKey (key)
open ScopeSupportFibres (Position)
open GraphEntry (bare)
open GraphKit (Scope Claim Gate assumeGate lift tail)
open private LaverWA0.MoveLive.valueHigher from Q5Bounds.Compiler.Operands

variable {V rank child d : Nat} {j : Fin (V+1)}

private theorem bareSmall {m : Nat} {x y : Position m} (h : x < y) :
    IsSmallAt V (bare x) (bare y) := by
  refine .inr ⟨y,rfl,?_⟩
  intro z hz
  have eq : x = z := Option.some.inj hz
  exact eq ▸ h

theorem belowAt (a b : Raw names)
    (fact : ∀ {m : Nat} {p w q r D : Position m} {J J₀}, Window tables p w q r D J J₀ →
      IsSmallAt V (raw (fill p w q r D J) a) (raw (fill p w q r D J) b)) :
    Claim (fun m => context m j rank child d) (below a b) 0 := by
  refine ⟨.mark (.call 1 [0]),?_⟩
  intro m x s E vs _ hx _ h frame
  obtain ⟨c,_,p,w,q,r,J,_,_,_,_,_,win,_,_,eq⟩ := h
  rw [eq] at frame
  obtain ⟨k,_,rfl,caller,_⟩ := frame.uncons
  have live : Within (s.coords 0) (raw (fill p w q r (c 0) J) b) :=
    (arg m b (valueTerm_all b)).live (GraphSetup.live win)
  change E s (.kont ((atForm m (below a b)).run (fill p w q r (c 0) J))) k at caller
  rw [read_below _ a b (valueTerm_all a) (valueTerm_all b)] at caller
  refine Checked.mark (fact win.window) live ?_
  intro G _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

def order : Form names :=
  (((below critical left).conj (below follow right)).conj (below left follow)).conj
    ((below image right).conj (edge graph image follow))

theorem order_claim (one : 1 ≤ V) :
    Claim (fun m => context m j rank child d) order 12 := by
  have pw : Claim (fun m => context m j rank child d) (below critical left) 0 :=
    belowAt _ _ (fun h => bareSmall (h.pw.trans (h.wq.trans h.mid)))
  have uf : Claim (fun m => context m j rank child d) (below follow right) 0 :=
    belowAt _ _ (fun h => bareSmall h.finish)
  have wq : Claim (fun m => context m j rank child d) (below left follow) 0 :=
    belowAt _ _ (fun h => bareSmall h.step)
  have qr : Claim (fun m => context m j rank child d) (below image right) 0 :=
    belowAt _ _ (fun h => bareSmall h.qr)
  have qt : Claim (fun m => context m j rank child d) (edge graph image follow) 0 := by
    refine ⟨.mark (.call 1 [0]), fun m => edgeAt image follow ?_⟩
    intro p w q r D J J₀ win
    refine ⟨J,rfl,rfl,?_⟩
    intro _ i hi
    have eq : ScopeSupportFibres.move tables m J q = i := Option.some.inj hi
    exact eq ▸ win.finish.trans win.rd
  exact ((pw.both uf one).both wq one).both (qr.both qt one) one

theorem twoEdges_claim (one : 1 ≤ V) :
    Claim (fun m => context m j rank child d) twoEdges 6 := by
  have pq : Claim (fun m => context m j rank child d) (edge graph critical image) 0 := by
    refine ⟨.mark (.call 1 [0]), fun m => edgeAt critical image ?_⟩
    intro p w q r D J J₀ win
    refine ⟨J,rfl,congrArg bare win.first.symm,?_⟩
    intro _ i hi
    have eq : q = i := Option.some.inj hi
    exact eq ▸ win.qr.trans win.rd
  have wr : Claim (fun m => context m j rank child d) (edge graph left right) 0 := by
    refine ⟨.mark (.call 1 [0]), fun m => edgeAt left right ?_⟩
    intro p w q r D J J₀ win
    refine ⟨J,rfl,congrArg bare win.second.symm,?_⟩
    intro _ i hi
    have eq : r = i := Option.some.inj hi
    exact eq ▸ win.rd
  exact pq.both wr one

private abbrev inputs : Ctx := .raw :: names
private def argument : Raw inputs := .fvar .here
private def limit : Raw inputs := right.weakenFree Kind.raw
private def startAt : Raw inputs := critical.weakenFree Kind.raw
private def g : Cls inputs := graph.weakenFree Kind.raw
private def gExt : Cls (.raw::inputs) := .fvar (.there (.there .here))
private def xExt : Raw (.raw::inputs) := .fvar (.there .here)
private def output : Form (.raw::inputs) :=
  edge gExt xExt (.fvar .here)

def total : Form names :=
  ((below argument limit).imp (output.existsFreeTop Kind.raw)).forallFreeTop Kind.raw

def fixed : Form names :=
  ((below argument startAt).imp (edge g argument argument)).forallFreeTop Kind.raw

private theorem total_body :
    Claim (assumeGate (lift (fun m => context m j rank child d) .raw)
      (.mark argument limit)) (output.existsFreeTop Kind.raw) 0 := by
  refine ⟨.mark (.wrap (.call 1 [0])),?_⟩
  intro m x s E vs _ _ _ h frame
  obtain ⟨⟨c,_,p,w,q,r,J,_,_,_,_,_,win,_,_,eq⟩,small⟩ := h
  obtain ⟨k,_,rfl,caller,_⟩ := frame.uncons
  have gr : cls x g = .graph (key (c 0) J) :=
    congrArg (fun y : (space m names).carrier => cls y graph) eq
  have atR : raw x limit = bare r :=
    congrArg (fun y : (space m names).carrier => raw y right) eq
  change IsSmallAt V (raw x argument) (raw x limit) at small
  rw [atR] at small
  have fit : Within r (raw x argument) := (small_iff (show guardAt V (bare r) = some r from rfl)).mp small
  obtain ⟨y,edgeY,low⟩ := win.total fit
  have valid : Live s y := LaverWA0.MoveLive.valueHigher low win.live.le
  refine Checked.certify (graphAtom (F := Kind.raw::inputs) (k := key (c 0) J) (σ := cons y x)
    (g := gExt) (u := xExt) (v := .fvar .here)
    rfl rfl rfl gr edgeY) ?_
  intro G keep prior token
  refine Checked.wrap (p := output.abstractFreeTop) (β := empty m) (σ := x) y valid
    (keep.convert token (read_abstract tables output (empty m) x y).symm) ?_
  intro H _ old proof
  exact Checked.call rfl rfl (old _ _ _ (prior _ _ _ caller)) (.ret proof)

private theorem fixed_body :
    Claim (assumeGate (lift (fun m => context m j rank child d) .raw)
      (.mark argument startAt)) (edge g argument argument) 0 := by
  refine ⟨.mark (.call 1 [0]),?_⟩
  intro m x s E vs _ _ _ h frame
  obtain ⟨⟨c,_,p,w,q,r,J,_,_,_,_,_,win,_,_,eq⟩,small⟩ := h
  obtain ⟨_,_,rfl,caller,_⟩ := frame.uncons
  have gr : cls x g = .graph (key (c 0) J) :=
    congrArg (fun y : (space m names).carrier => cls y graph) eq
  have atP : raw x startAt = bare p :=
    congrArg (fun y : (space m names).carrier => raw y critical) eq
  change IsSmallAt V (raw x argument) (raw x startAt) at small
  rw [atP] at small
  have fit : Within p (raw x argument) := (small_iff (show guardAt V (bare p) = some p from rfl)).mp small
  have high : p < c 0 := win.window.pw.trans (win.window.wq.trans
    (win.window.qr.trans win.window.rd))
  have rel : Edge tables (key (c 0) J) (raw x argument) (raw x argument) :=
    ⟨J,rfl,(fit.fix J win.window.crit.ge).symm,fun _ =>
      LaverWA0.MoveLive.valueHigher fit high.le⟩
  refine Checked.certify (graphAtom (σ := x) (g := g) (u := argument) (v := argument)
    rfl rfl rfl gr rel) ?_
  intro H _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

theorem total_claim (wide : 4 ≤ V) :
    Claim (fun m => context m j rank child d) total 6 := by
  have h := total_body (j := j) (rank := rank) (child := child) (d := d)
  exact (h.guard (show 2 ≤ V by omega)).all wide

theorem fixed_claim (wide : 4 ≤ V) :
    Claim (fun m => context m j rank child d) fixed 6 := by
  have h := fixed_body (j := j) (rank := rank) (child := child) (d := d)
  exact (h.guard (show 2 ≤ V by omega)).all wide

def basics : Form names := (twoEdges.conj order).conj (total.conj fixed)

theorem basics_rank : formulaRank basics = 4 := rfl

theorem basics_claim (wide : 5 ≤ V) :
    Claim (fun m => context m j rank child d) basics 21 := by
  have one : 1 ≤ V := by omega
  have four : 4 ≤ V := by omega
  exact ((twoEdges_claim one).both (order_claim one) one).both
    ((total_claim four).both (fixed_claim four) wide) wide

end Q5Bounds.Q5.Lower.GraphSetup
