import Q5Bounds.Q5.Lower.ReserveInstall
import Q5Bounds.Q5.Lower.Relay
import Q5Bounds.Q5.Lower.Epsilon
import Q5Bounds.Q5.Lower.ReserveDecoder

/-! # A graph certificate for newly supplied raw arguments

The public radius stays at the birth guard during the initial allocation.
We therefore retain a second representative J₀ of the key. Its last
equation, J₀(r)=D, lets us supply an edge for any argument below r,
including an argument that first arrives after the heap has moved. -/

namespace Q5Bounds.Q5.Lower

open FiniteTable LaverWA0
open ScopeSupportFibres (Position move)
open MoveReserve (through through_mono through_gap_iff square rebase)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveEntryOwner (Within Obj rename)
open MoveGraphRadiusKey (key)
open MoveLive (Edge)

variable {m V a b J G J₀ d : Nat} {A : BinaryFamily} {s t : Base m V}
    {p w q r D : Position m} {j : Fin (V+1)}

structure Window (A : BinaryFamily) (p w q r D : Position m) (J J₀ : Nat) : Prop where
  crit : signature m J = p.val
  pw : p < w
  wq : w < q
  qr : q < r
  first : ScopeSupportFibres.move A m J p = q
  second : ScopeSupportFibres.move A m J w = r
  next : r < ScopeSupportFibres.move A m J q
  inside : ScopeSupportFibres.move A m J q < D
  old : ScopeSupportFibres.move A m J₀ r = D
  agrees : congruent m D.val J J₀

theorem Window.keep (h : Window A p w q r D J J₀)
    (fs : List Nat) (room : (through A fs D).val < m) :
    Window A (through A fs p) (through A fs w) (through A fs q) (through A fs r)
      (through A fs D) (rebase A m fs J) (rebase A m fs J₀) := by
  have strict {x y : Position m} (xy : x < y) (yd : y ≤ D) :=
    (through_gap_iff A fs xy).2 (Nat.lt_of_le_of_lt (through_mono A fs (xy.le.trans yd)) room)
  refine ⟨MoveDecodedReserve.signatureAfter fs J _ h.crit,
    strict h.pw (h.wq.trans (h.qr.trans (h.next.trans h.inside))).le,
    strict h.wq (h.qr.trans (h.next.trans h.inside)).le,
    strict h.qr (h.next.trans h.inside).le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [square,h.first]
  · rw [square,h.second]
  · rw [square]; exact strict h.next h.inside.le
  · rw [square]; exact strict h.inside le_rfl
  · rw [square,h.old]
  · clear room strict
    induction fs with
    | nil => exact h.agrees
    | cons a fs ih => exact congruent_transport A m ih a

theorem Window.total (h : Window A p w q r D J J₀) (cap : D.val < m)
    {x : Obj m} (small : Within r x) :
    ∃ y, Edge A (key D J) x y ∧ Within D y := by
  have read : J % 2 ^ D.val = J₀ % 2 ^ D.val := by
    simpa only [congruent,Nat.min_eq_left cap.le] using h.agrees
  have same : key D J = key D J₀ := by
    unfold key
    congr 1
    exact Fin.ext read
  have low : Within D (rename A [J₀] x) := by
    have old : through A [J₀] r = D := h.old
    have ok := small.keep (A := A) [J₀] (by rwa [old])
    rwa [old] at ok
  exact ⟨_,⟨J₀,same,rfl,fun _ => low⟩,low⟩

/-- Before publishing the key, a push at or above D leaves the small
cutoff parameters fixed. J₀ deliberately stays put at this stage. -/
theorem Window.push (h : Window A p w q r D J J₀) (crit : D.val ≤ signature m a) :
    Window A p w q r D ((A m).mul a J) J₀ := by
  have fixes {x : Position m} (lt : x < D) : ScopeSupportFibres.move A m a x = x :=
    Fin.ext (fixes_below_signature A m a _ (Nat.lt_of_lt_of_le lt crit))
  have fr := fixes (h.next.trans h.inside)
  have fq := fixes (h.qr.trans (h.next.trans h.inside))
  have fw := fixes (h.wq.trans (h.qr.trans (h.next.trans h.inside)))
  have fp := fixes (h.pw.trans (h.wq.trans (h.qr.trans (h.next.trans h.inside))))
  have eq (x : Position m) (fix : ScopeSupportFibres.move A m a x = x) :
      ScopeSupportFibres.move A m ((A m).mul a J) x = ScopeSupportFibres.move A m a (ScopeSupportFibres.move A m J x) := by
    have u := square A [a] J x
    change ScopeSupportFibres.move A m ((A m).mul a J) (ScopeSupportFibres.move A m a x) = _ at u
    rwa [fix] at u
  refine ⟨?_,h.pw,h.wq,h.qr,?_,?_,?_,?_,h.old,
    congruent_trans (congruent_lower (app_critical A m a J) crit) h.agrees⟩
  · rw [signature_mul, h.crit]; exact congrArg Fin.val fp
  · rw [eq p fp,h.first,fq]
  · rw [eq w fw,h.second,fr]
  · rw [eq q fq,fixes h.inside]; exact h.next
  · rw [eq q fq,fixes h.inside]; exact h.inside

/-- Give row j a spare predecessor, retaining the other coordinates
and the final budget point. -/
theorem initialise (input : LiftData A m (last V d + 1) j.val) (lo : 2 ≤ j.val) :
    ∃ (s : Base m V) (p w q r : Position m) (J G : Nat),
      Reserve A d s ∧ Window A p w q r (s.coords 0) J J ∧
      Relay A s j (s.coords 0) J G := by
  obtain ⟨z,J,G,w,q,r,g,crit,first,second,pw,wq,qr,rq,qd,rd,gsig,agree⟩ := input
  let skip (i : Nat) := if i < j.val then i else i+1
  have inc {i k : Nat} (ik : i < k) (_ : k ≤ last V d) : skip i < skip k := by
    unfold skip; split <;> split <;> omega
  have hj : j.val ≤ last V d := by unfold last; omega
  have lim : skip (last V d) ≤ last V d + 1 := by unfold skip; split <;> omega
  have selected := g.select skip inc lim
  let s := selected.frame (V := V) (d := d)
  have row (i) : (s.coords i).val = z (skip i.val) := rfl
  have zero : (s.coords 0).val = z 0 := by rw [row]; exact congrArg z (if_pos (by change 0 < j.val; omega))
  have cap := g.live (i := 0) (Nat.zero_le _)
  rw [rd] at qd
  let P : Position m := ⟨0,by omega⟩
  let W : Position m := ⟨w,by omega⟩
  let Q : Position m := ⟨q,by omega⟩
  let R : Position m := ⟨r,by omega⟩
  refine ⟨s,P,W,Q,R,J,G,selected.reserve,
    ⟨crit,pw,wq,qr,Fin.ext first,Fin.ext second,rq,?_,Fin.ext (rd.trans zero.symm),congruent_refl ..⟩,
    ⟨le_rfl,by rw [zero,gsig],?_⟩⟩
  · exact qd.trans_eq zero.symm
  · let b : Position m := ⟨z j.val,Nat.lt_succ_of_lt (g.live (by omega))⟩
    refine ⟨b,?_,?_⟩
    · change z j.val < z (skip j.val)
      exact g.strict (by simp [skip]) (by simp [skip]; omega)
    · intro i hi
      have eq : (s.coords i).val = z i.val := by rw [row]; exact congrArg z (if_pos hi)
      obtain ⟨same,lt⟩ := agree i.val hi
      refine ⟨Fin.ext ?_, ?_⟩
      · change act A m J (s.coords i).val = act A m G (s.coords i).val
        rwa [eq]
      · change act A m G (s.coords i).val < z j.val
        rwa [eq]

/-- Once the first declaration has run, the graph key at the original
radius is live, and the strong decoder and the relay use the same frame. -/
structure Installed (A : BinaryFamily) (s : Base m V) (j : Fin (V+1))
    (p w q r D : Position m) (J G J₀ : Nat) : Prop where
  live : D < s.coords 0
  window : Window A p w q r D J J₀
  relay : Relay A s j D J G

theorem Installed.keep (h : Installed A s j p w q r D J G J₀) {fs}
    (rows : Rows A fs s t j.val) :
    Installed A t j (through A fs p) (through A fs w) (through A fs q)
      (through A fs r) (through A fs D) (rebase A m fs J) (rebase A m fs G) (rebase A m fs J₀) := by
  have le : through A fs D ≤ t.coords 0 := by
    rw [rows 0 (Nat.zero_le _)]
    exact through_mono A fs h.live.le
  have room := Nat.lt_of_le_of_lt (le.trans ((t.rows 0).trans t.bounded)) t.inside
  refine ⟨?_, h.window.keep fs room, h.relay.keep rows⟩
  rw [rows 0 (Nat.zero_le _)]
  exact (through_gap_iff A fs h.live).2 room

theorem Installed.total (h : Installed A s j p w q r D J G J₀) {x : Obj m}
    (small : Within r x) : ∃ y, Edge A (key D J) x y ∧ Within D y :=
  h.window.total (Nat.lt_of_le_of_lt (h.live.le.trans ((s.rows 0).trans s.bounded)) s.inside) small

/-- The active relay's private actors move with the frame, while the
public radius of the newly issued key stays at the old frontier. -/
theorem publish {fs} (win : Window A p w q r (s.coords 0) J J)
    (relay : Relay A s j (s.coords 0) J G) (rows : Rows A fs s t V)
    (high : ∀ a ∈ fs, (s.coords 0).val ≤ signature m a) (gap : s.coords 0 < t.coords 0) :
    Installed A t j p w q r (s.coords 0) (rebase A m fs J) (rebase A m fs G) J := by
  have newer := relay.keep (t := t) (fs := fs) fun i _ =>
    rows i (Nat.le_of_lt_succ i.isLt)
  refine ⟨gap, ?_, gap.le, ?_, newer.margin⟩
  · clear rows newer
    induction fs with
    | nil => exact win
    | cons a fs ih => exact (ih fun b hb => high b (.tail _ hb)).push (high a (.head _))
  · apply Nat.le_trans (Fin.le_def.mp gap.le)
    rw [rows 0 (Nat.zero_le _)]
    exact newer.fixes

open MoveLiveNest (Strong)
open MoveEntryDecoder (VectorAt moved)
open MoveEntryTwiceTrace (Entry)
open MoveEntryReserve (Image image)

/-- The installation includes a saved restriction procedure and its row
of entry, the strong decoder, and the two actions for graph transfer.
They share the old guard and the same active world. -/
def Services (A : BinaryFamily) (s : Base m V) (j : Fin (V+1)) (rank child d : Nat) :=
  ∃ (c : VectorAt m V) (a : Nat) (p w q r : Position m) (J G J₀ : Nat) (u : Base m V),
    Strong A c rank s a ∧ (∀ i, c i < s.coords 0) ∧ Installed A s j p w q r (c 0) J G J₀ ∧
    Entry s u j ∧ NestPlan A d child (c 0) u

variable {rank child : Nat}

theorem Services.keep {fs} (h : Services A s j rank child d)
    (rows : Rows A fs s t V) : Services A t j rank child d := by
  obtain ⟨c,a,p,w,q,r,J,G,J₀,u,key,small,window,slot,nest⟩ := h
  have all (i : Fin (V+1)) := rows i (Nat.le_of_lt_succ i.isLt)
  have room (i : Fin (V+1)) : (through A fs (s.coords i)).val < m := by
    rw [← all i]
    exact Nat.lt_of_le_of_lt ((t.rows i).trans t.bounded) t.inside
  have safe := Nat.lt_of_le_of_lt (through_mono A fs slot.edge.le) (room j)
  obtain ⟨v,eq⟩ := image u fs safe
  refine ⟨moved A fs c, rebase A m fs a, _,_,_,_,_,_,_,v,key.keep rows, ?_,
    window.keep (t := t) (fs := fs) (fun i _ => all i), ⟨?_,?_⟩, nest.keep eq⟩
  · intro i
    rw [all]
    exact (through_gap_iff A fs (small i)).2
      (Nat.lt_of_le_of_lt (through_mono A fs (small i).le) (room 0))
  · rw [eq.budget,all]
    exact (through_gap_iff A fs slot.edge).2 safe
  · intro i hi
    rw [all,eq.row,slot.low i hi]

def Ready (A : BinaryFamily) (s : Base m V) (j : Fin (V+1)) (rank child d : Nat) :=
  Reserve A d s ∧ Services A s j rank child d

theorem prepareAt (hm : PeriodAtLeast32 (A m)) (wide : rank+2 ≤ V) (sub : child+2 ≤ V)
    (cost : last V (d+11) + 1 ≤ gridLimit) :
    ∃ t : Base m V, Ready A t ⟨rank+2,by omega⟩ rank child d := by
  let k : Fin (V+1) := ⟨rank+2,by omega⟩
  have lo : 2 ≤ k.val := by unfold k; simp
  have data := fundedDiagram hm cost lo (by unfold last k; simp; omega)
  obtain ⟨s,p,w,q,r,J,G,funds,win,relay⟩ := initialise (j := k) data lo
  obtain ⟨t,u,a,fs,run,_,rows,key,fit,slot,_,plan,crit,_⟩ := funds.install wide sub
  exact ⟨t,run,s.coords,a,p,w,q,r,_,_,J,u,key,fit,
    publish win relay rows crit (fit 0),slot,plan⟩

end Q5Bounds.Q5.Lower
