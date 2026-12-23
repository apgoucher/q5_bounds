import Q5Bounds.Q5.Lower.Two.Dual
import Q5Bounds.Q5.Lower.Two.Diagram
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
  mid : q < ScopeSupportFibres.move A m J w
  step : ScopeSupportFibres.move A m J w < ScopeSupportFibres.move A m J q
  finish : ScopeSupportFibres.move A m J q < r
  second : ScopeSupportFibres.move A m J (ScopeSupportFibres.move A m J w) = r
  rd : r < D
  old : ScopeSupportFibres.move A m J₀ r = D
  agrees : congruent m D.val J J₀

theorem Window.keep (h : Window A p w q r D J J₀)
    (fs : List Nat) (room : (through A fs D).val < m) :
    Window A (through A fs p) (through A fs w) (through A fs q) (through A fs r)
      (through A fs D) (rebase A m fs J) (rebase A m fs J₀) := by
  have strict {x y : Position m} (xy : x < y) (yd : y ≤ D) :=
    (through_gap_iff A fs xy).2 (Nat.lt_of_le_of_lt (through_mono A fs (xy.le.trans yd)) room)
  refine ⟨MoveDecodedReserve.signatureAfter fs J _ h.crit,
    strict h.pw (h.wq.trans (h.qr.trans h.rd)).le,
    strict h.wq (h.qr.trans h.rd).le,
    strict h.qr h.rd.le, ?_, ?_, ?_, ?_, ?_, strict h.rd le_rfl, ?_, ?_⟩
  · rw [square,h.first]
  · rw [square]; exact strict h.mid (h.step.trans (h.finish.trans h.rd)).le
  · rw [square,square]; exact strict h.step (h.finish.trans h.rd).le
  · rw [square]; exact strict h.finish h.rd.le
  · rw [square,square,h.second]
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
  have fr := fixes h.rd
  have fq := fixes (h.qr.trans h.rd)
  have fw := fixes (h.wq.trans (h.qr.trans h.rd))
  have fp := fixes (h.pw.trans (h.wq.trans (h.qr.trans h.rd)))
  have fmid := fixes (h.step.trans (h.finish.trans h.rd))
  have fend := fixes (h.finish.trans h.rd)
  have eq (x : Position m) (fix : ScopeSupportFibres.move A m a x = x) :
      ScopeSupportFibres.move A m ((A m).mul a J) x = ScopeSupportFibres.move A m a (ScopeSupportFibres.move A m J x) := by
    have u := square A [a] J x
    change ScopeSupportFibres.move A m ((A m).mul a J) (ScopeSupportFibres.move A m a x) = _ at u
    rwa [fix] at u
  refine ⟨?_,h.pw,h.wq,h.qr,?_,?_,?_,?_,?_,h.rd,h.old,
    congruent_trans (congruent_lower (app_critical A m a J) crit) h.agrees⟩
  · rw [signature_mul, h.crit]; exact congrArg Fin.val fp
  · rw [eq p fp,h.first,fq]
  · rw [eq w fw,fmid]; exact h.mid
  · rw [eq w fw,fmid,eq q fq,fend]; exact h.step
  · rw [eq q fq,fend]; exact h.finish
  · rw [eq w fw,fmid,eq _ fmid,h.second,fr]

/-- Give row j a spare predecessor, retaining the other coordinates
and the final budget point. -/
theorem initialise (input : Two.Diagram A m (last V d + 1) j.val) (lo : 2 ≤ j.val) :
    ∃ (s : Base m V) (p w q r : Position m) (J G : Nat),
      Reserve A d s ∧ Window A p w q r (s.coords 0) J J ∧
      Dual A s j r (s.coords 0) J G := by
  obtain ⟨z,w,q,u,v,r,J,G,g,pw,wq,qu,uv,vr,rz,crit,first,mid,step,second,gsig,jump,rd,agree⟩ := input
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
  let P : Position m := ⟨0,by omega⟩
  let W : Position m := ⟨w,by omega⟩
  let Q : Position m := ⟨q,by omega⟩
  let R : Position m := ⟨r,by omega⟩
  have rsmall : R < s.coords 0 := Fin.lt_def.mpr (lt_of_lt_of_eq rz zero.symm)
  have win : Window A P W Q R (s.coords 0) J J := by
    refine ⟨crit,pw,wq,qu.trans (uv.trans vr),Fin.ext first,?_,?_,?_,?_,rsmall,
        Fin.ext (rd.trans zero.symm),congruent_refl ..⟩
    · change q < act A m J w
      rwa [mid]
    · change act A m J w < act A m J q
      rwa [mid,step]
    · change act A m J q < r
      rwa [step]
    · apply Fin.ext
      change act A m J (act A m J w) = r
      rwa [mid]
  let b : Position m := ⟨z j.val,Nat.lt_succ_of_lt (g.live (by omega))⟩
  have small : b < s.coords j := by
    change z j.val < z (skip j.val)
    exact g.strict (by simp [skip]) (by simp [skip]; omega)
  have common (i : Fin (V+1)) (hi : i < j) :
      ScopeSupportFibres.move A m ((A m).mul G J) (s.coords i) = ScopeSupportFibres.move A m G (s.coords i) ∧
      ScopeSupportFibres.move A m ((A m).mul G G) (s.coords i) = ScopeSupportFibres.move A m G (s.coords i) ∧
      ScopeSupportFibres.move A m G (s.coords i) < b := by
    have eq : (s.coords i).val = z i.val := by rw [row]; exact congrArg z (if_pos hi)
    obtain ⟨X,Y,lt⟩ := agree i.val hi
    refine ⟨Fin.ext ?_,Fin.ext ?_,?_⟩
    · change act A m ((A m).mul G J) (s.coords i).val = act A m G (s.coords i).val
      rwa [eq]
    · change act A m ((A m).mul G G) (s.coords i).val = act A m G (s.coords i).val
      rwa [eq]
    · change act A m G (s.coords i).val < z j.val
      rwa [eq]
  refine ⟨s,P,W,Q,R,J,G,selected.reserve,win,⟨rsmall.le,gsig.ge,b,small,?_⟩,
     ⟨le_rfl,?_,b,small,?_⟩,win.old.ge,?_⟩
  · exact fun i hi => ⟨(common i hi).1,(common i hi).2.2⟩
  · rw [signature_mul,gsig,jump,zero]
  · intro i hi
    obtain ⟨_,e,l⟩ := common i hi
    exact ⟨e.symm,e.trans_lt l⟩
  · exact (Fin.ext (jump.trans zero.symm)).ge

/-- Once the first declaration has run, the graph key at the original
radius is live, and the strong decoder and the relay use the same frame. -/
structure Installed (A : BinaryFamily) (s : Base m V) (j : Fin (V+1))
    (p w q r D : Position m) (J G J₀ : Nat) : Prop where
  live : D < s.coords 0
  window : Window A p w q r D J J₀
  relay : Dual A s j r D J G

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
    (relay : Dual A s j r (s.coords 0) J G) (rows : Rows A fs s t V)
    (high : ∀ a ∈ fs, (s.coords 0).val ≤ signature m a) (gap : s.coords 0 < t.coords 0) :
    Installed A t j p w q r (s.coords 0) (rebase A m fs J) (rebase A m fs G) J := by
  have newer := relay.keep (t := t) (fs := fs) fun i _ =>
    rows i (Nat.le_of_lt_succ i.isLt)
  refine ⟨gap, ?_, ?_⟩
  · clear rows newer
    induction fs with
    | nil => exact win
    | cons a fs ih => exact (ih fun b hb => high b (.tail _ hb)).push (high a (.head _))
  · have fix : through A fs r = r := by
      clear rows newer
      induction fs with
      | nil => rfl
      | cons a fs ih =>
        change ScopeSupportFibres.move A m a (through A fs r) = r
        rw [ih (fun b hb => high b (.tail _ hb))]
        exact Fin.ext (fixes_below_signature A m a _ (Nat.lt_of_lt_of_le win.rd (high a (.head _))))
    rw [fix] at newer
    apply newer.shorten
    rw [← rows 0 (Nat.zero_le _)]
    exact gap.le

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

/-- The table supports every diagram requested by the compiler for
proofs of length at most B. The same table handles all such requests. -/
def Two.Pays (m B : Nat) : Prop :=
  ∀ {n s : Nat}, n ≤ bill B → 2 ≤ s → s < n → Two.Diagram tables m n s

private theorem last_ge_three (v d : Nat) : 3 ≤ last v (cutCost d 18 + 11) + 1 := by
  unfold last cutCost
  omega

theorem Two.Pays.pos {B : Nat} (h : Two.Pays m B) : 0 < m := by
  have w : 3 ≤ bill B := last_ge_three (capCost B) (capCost B)
  obtain ⟨_,_,_,_,_,_,_,_,g,_⟩ := h w (Nat.le_refl 2) (by decide)
  exact (Nat.zero_le _).trans_lt g.cap

theorem prepareAt {B : Nat} (hm : Two.Pays m B) (wide : rank+2 ≤ V) (sub : child+2 ≤ V)
    (cost : last V (d+11) + 1 ≤ bill B) :
    ∃ t : Base m V, Ready tables t ⟨rank+2,by omega⟩ rank child d := by
  let k : Fin (V+1) := ⟨rank+2,by omega⟩
  have lo : 2 ≤ k.val := by unfold k; simp
  have data := hm cost lo (by unfold last k; simp; omega)
  obtain ⟨s,p,w,q,r,J,G,funds,win,relay⟩ := initialise (j := k) data lo
  obtain ⟨t,u,a,fs,run,_,rows,key,fit,slot,_,plan,crit,_⟩ := funds.install wide sub
  exact ⟨t,run,s.coords,a,p,w,q,r,_,_,J,u,key,fit,
    publish win relay rows crit (fit 0),slot,plan⟩

end Q5Bounds.Q5.Lower
