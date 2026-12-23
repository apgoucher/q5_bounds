import Q5Bounds.Q5.Lower.GraphEntry
import Q5Bounds.Q5.Lower.Setup

namespace Q5Bounds.Q5.Lower.GraphSetup
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveLive MoveLive.Source
open MoveEntryOwner (Tuple Value)
open MoveEntryDecoder (VectorAt moved)
open MovePullFunding (Base)
open MoveLiveNest (Strong)
open MoveReserve (through rebase through_gap_iff through_mono)
open MoveEntryTwiceTrace (Entry)
open MoveGraphRadiusKey (key route_key)
open ScopeSupportFibres (Position)
open GraphEntry (bare)
open Replay (localLimit serviceContext)

variable {m V rank child d L : Nat} {j : Fin (V+1)} {s : Base m V}

/-- The newest free variable is the graph key. -/
abbrev names : Ctx := [.cls,.raw,.raw,.raw,.raw,.raw,.raw]

def graph : Cls names := .fvar .here
def outer : Raw names := .fvar (.there .here)
def right : Raw names := .fvar (.there (.there .here))
def image : Raw names := .fvar (.there (.there (.there .here)))
def left : Raw names := .fvar (.there (.there (.there (.there .here))))
def critical : Raw names := .fvar (.there (.there (.there (.there (.there .here)))))

/-- This is the image of image, strictly between left and right. -/
def follow : Raw names := .fvar (.there (.there (.there (.there (.there (.there .here))))))

def fill (p w q r D : Position m) (J : Nat) : Tuple m names :=
  cons (.graph (key D J)) (cons (bare D) (cons (bare r) (cons (bare q)
    (cons (bare (ScopeSupportFibres.move tables m J w)) (cons (bare p)
      (cons (bare (ScopeSupportFibres.move tables m J q)) (empty m)))))))

theorem fill_move (fs : List Nat) (p w q r D : Position m) (J : Nat) :
    Eq (α := (space m names).carrier)
      ((space m names).act fs (fill p w q r D J))
      (fill (through tables fs p) (through tables fs w) (through tables fs q)
        (through tables fs r) (through tables fs D) (rebase tables m fs J)) := by
  funext i v
  cases v with
  | here => exact congrArg Value.graph (route_key tables fs D J)
  | there u =>
    cases u with
    | here => rfl
    | there u =>
      cases u with
      | here => rfl
      | there u =>
        cases u with
        | here => rfl
        | there u =>
          cases u with
          | here => exact congrArg bare (MoveReserve.square tables fs J w).symm
          | there u => cases u with
            | here => rfl
            | there u => cases u with
              | here => exact congrArg bare (MoveReserve.square tables fs J q).symm
              | there u => cases u

theorem live {p w q r D : Position m} {J G J₀ : Nat}
    (win : Installed tables s j p w q r D J G J₀) :
    (space m names).live (fill p w q r D J) s := by
  have rawOk (x : Position m) (h : x < s.coords 0) : Live s (bare x) := by
    intro y hy
    have eq : x = y := Option.some.inj hy
    exact eq ▸ h
  have ok : (space m []).live (empty m) s := fun {_} i => nomatch i
  have hr := win.window.rd.trans win.live
  have hq := win.window.qr.trans hr
  have hu := win.window.finish.trans hr
  have hw := win.window.step.trans hu
  have hp := win.window.pw.trans (win.window.wq.trans hq)
  have keyOk : Live s (.graph (key D J)) := win.live
  intro i v
  exact extendLive (extendLive (extendLive (extendLive (extendLive (extendLive
    (extendLive ok (rawOk _ hu)) (rawOk p hp)) (rawOk _ hw)) (rawOk q hq)) (rawOk r hr)) (rawOk D win.live)) keyOk v

/-- Keep both private services, including the suspended nest method,
alongside the exact public witnesses of the same graph. -/
def context (m : Nat) (j : Fin (V+1)) (rank child d : Nat) :
    Context (space m names) V where
  permit _ _ := True
  later _ _ _ _ := trivial
  replay _ _ _ _ := trivial
  holds x s :=
    ∃ (c : VectorAt m V) (a : Nat) (p w q r : Position m) (J G J₀ : Nat) (u : Base m V),
      Strong tables c rank s a ∧ (∀ i, c i < s.coords 0) ∧
      Installed tables s j p w q r (c 0) J G J₀ ∧ Entry s u j ∧
      NestPlan tables d child (c 0) u ∧
      @Eq (space m names).carrier (@x) (fill p w q r (c 0) J)
  keep := by
    intro x s t fs _ h rows
    obtain ⟨c,a,p,w,q,r,J,G,J₀,u,strong,small,win,slot,nest,eq⟩ := h
    have all (i : Fin (V+1)) := rows i (Nat.le_of_lt_succ i.isLt)
    have room (i : Fin (V+1)) : (through tables fs (s.coords i)).val < m := by
      rw [← all i]
      exact Nat.lt_of_le_of_lt ((t.rows i).trans t.bounded) t.inside
    have safe := Nat.lt_of_le_of_lt (through_mono tables fs slot.edge.le) (room j)
    obtain ⟨v,e⟩ := MoveEntryReserve.image u fs safe
    refine ⟨moved tables fs c,rebase tables m fs a,_,_,_,_,_,_,_,v,strong.keep rows,?_,
      win.keep (t := t) (fs := fs) (fun i _ => all i),⟨?_,?_⟩,nest.keep e,?_⟩
    · intro i
      rw [all]
      exact (through_gap_iff tables fs (small i)).2
        (Nat.lt_of_le_of_lt (through_mono tables fs (small i).le) (room 0))
    · rw [e.budget,all]
      exact (through_gap_iff tables fs slot.edge).2 safe
    · intro i hi
      rw [all,e.row,slot.low i hi]
    · exact (congrArg ((space m names).act fs) eq).trans (fill_move fs p w q r (c 0) J)

theorem start (h : Services tables s j rank child d) :
    ∃ x : (space m names).carrier, (space m names).live x s ∧
      (context m j rank child d).holds x s := by
  obtain ⟨c,a,p,w,q,r,J,G,J₀,u,strong,small,win,slot,nest⟩ := h
  exact ⟨_,live win,c,a,p,w,q,r,J,G,J₀,u,strong,small,win,slot,nest,rfl⟩

section
variable {F : Ctx} {i : Kind} {X : Space tables m} {C : Context X V} {code : Op}

/-- Forget the most recently assigned parameter in the result type.
The assignment remains available to the body and its saved caller. -/
private def tail (σ : Sub X (space m (i::F))) : Sub X (space m F) where
  run x := fun v => σ.run x (.there v)
  commute fs x := by
    funext k v
    exact congrArg (fun ρ : (space m (i::F)).carrier => ρ (.there v)) (σ.commute fs x)
  live h := fun v => σ.live h (.there v)

private theorem wrap_one (p : Form (i::F)) (σ : Sub X (space m (i::F)))
    (wide : formulaRank p + 1 ≤ V)
    (body : Build Clock.Only C [] ((atForm m p).reindex σ) d code) :
    Build Clock.Only C [] ((atForm m (p.existsFreeTop i)).reindex (tail σ)) (d+3)
      (.alloc (.wrap (.call 1 [0])) [0] (skip code)) := by
  let T := (atForm m (p.existsFreeTop i)).reindex (tail σ)
  rw [show d + 3 = cutCost d 0 from by simp [cutCost]]
  refine bind (S := (atForm m p).reindex σ) wide (body.weaken T.kont) ?_
  intro x s E vs keep hx _ _ frame
  obtain ⟨v,_,rfl,proof,rest⟩ := frame.uncons
  obtain ⟨k,_,rfl,caller,_⟩ := rest.uncons
  let y : Value m i := σ.run x .here
  have split : Eq (α := (space m (i::F)).carrier) (cons y ((tail σ).run x)) (σ.run x) := by
    funext _ j
    cases j <;> rfl
  have eq := read_abstract tables p (empty m) ((tail σ).run x) y
  have ty := congrArg (fun ρ : (space m (i::F)).carrier => read p (empty m) ρ) split
  have val := keep.convert proof (ty ▸ eq.symm)
  refine Checked.wrap (p := p.abstractFreeTop) (β := empty m) (σ := (tail σ).run x) y
    (σ.live hx .here) val ?_
  intro G _ old token
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret token)

/-- Close an arbitrary list of parameters from newest to oldest. -/
def close : {F : Ctx} → Form F → Sentence language
  | [], p => p
  | i::_, p => close (p.existsFreeTop i)

def wraps : Ctx → Op → Op
  | [], code => code
  | _::F, code => wraps F (.alloc (.wrap (.call 1 [0])) [0] (skip code))

private def constant (X : Space tables m) : Sub X (space m []) where
  run _ := empty m
  commute _ _ := by funext _ i; cases i
  live _ := fun v => nomatch v

theorem close_all (p : Form F) (σ : Sub X (space m F))
    (wide : formulaRank p + 1 ≤ V) (two : 2 ≤ V)
    (body : Build Clock.Only C [] ((atForm m p).reindex σ) d code) :
    Build Clock.Only C [] ((atForm m (close p)).reindex (constant X)) (d+3*F.length)
      (wraps F code) := by
  induction F generalizing code d with
  | nil =>
    have same : σ = constant X := by
      cases σ with
      | mk a b c =>
        have e : a = (constant X).run := by funext _ _ t; cases t
        subst a
        rfl
    subst σ
    exact body
  | cons i F ih =>
    have w : formulaRank (p.existsFreeTop i) + 1 ≤ V := by
      simp only [Formula.existsFreeTop,formulaRank,Formula.abstractFreeTop,formulaRank_subst]
      cases i <;> simp only [sortRank] <;> omega
    rw [List.length_cons,show d + 3*(F.length+1) = d+3+3*F.length from by omega]
    exact ih (p.existsFreeTop i) (tail σ) w (wrap_one p σ wide body)

end

variable {code : Op}

/-- The service chooses the public witnesses once. All subsequent
allocations must preserve the assignment supplied to the open body. -/
theorem package (p : Form names) (wide : formulaRank p + 1 ≤ V) (two : 2 ≤ V)
    (body : Build Clock.Only (context m j rank child L) [] (atForm m p) d code) :
    Build Clock.Only (serviceContext m j rank child L) [] (atForm m (close p))
      (d+21) (wraps names code) := by
  have h := close_all (C := context m j rank child L) (code := code) (d := d)
    p (ident m names) wide two body
  intro x s E vs keep _ money service frame
  obtain ⟨y,good,registered⟩ := start (s := s) (j := j) (rank := rank) (child := child)
    (d := L) service
  have eq : @Eq (space m []).carrier (@x) (empty m) := by funext _ i; cases i
  rw [eq] at frame
  exact h y s E vs keep good money registered frame

/-- The graph installation is independent of the proof chosen for replay.
The seven existential introductions cost twenty-one points in all. -/
theorem install {j : Fin (capCost L+1)} (p : Form names)
    (reach : j.val = rank + 2) (below : child + 2 ≤ capCost L)
    (wide : formulaRank p + 1 ≤ capCost L) (room : d + 27 ≤ localLimit L)
    (body : ∀ m, Build Clock.Only
      (context m j rank child (cutCost (localLimit L+3) 18))
      [] (atForm m p) d code) :
    FiniteTest.Install (close p) L := by
  refine ⟨rank,child,j,wraps names code,reach,below,?_⟩
  intro m x s E vs keep active funds
  exact package p wide (by omega) (body m) x s E vs keep active
    (funds.shorten (show d+21 ≤ localLimit L-6 by omega))

/-- A graph atom proved at the current tuple can be returned directly. -/
theorem edgeAt (u v : Raw names)
    (hit : ∀ {p w q r D : Position m} {J J₀}, Window tables p w q r D J J₀ →
      Edge tables (key D J) (raw (fill p w q r D J) u) (raw (fill p w q r D J) v)) :
    Build Clock.Only (context m j rank child L) [] (atForm m (edge graph u v)) 0
      (.mark (.call 1 [0])) := by
  intro x s E vs _ _ _ h frame
  obtain ⟨c,a,p,w,q,r,J,G,J₀,t,_,_,win,_,_,eq⟩ := h
  rw [eq] at frame
  obtain ⟨_,_,rfl,caller,_⟩ := frame.uncons
  refine Checked.certify (graphAtom (g := graph) (u := u) (v := v)
    (σ := fill p w q r (c 0) J) rfl (valueTerm_all u) (valueTerm_all v)
    rfl (hit win.window)) ?_
  intro H _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

def twoEdges : Form names := (edge graph critical image).conj (edge graph left right)

end Q5Bounds.Q5.Lower.GraphSetup
