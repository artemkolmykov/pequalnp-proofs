import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83327_aux

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 64

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 32 := ((x >>> 32) ^^^ x).setWidth 32
def cuts (ws : List W) : BitVec 32 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 32) ++ (0 : BitVec 32)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 32) (w : W) : Prop :=
  w.getLsbD (32 + i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 32) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha, hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 32 + i.val < 64 := by omega
  have hi' : i.val < 64 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 32) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 32)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n + 1) && (cuts ws == -1) && optimized n (n + 1 - ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s, hs, hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n + 1 - ws.length + ws.length = n + 1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | ⟨u, hu, he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u, Finset.mem_insert_of_mem hu, he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl | rfl | ⟨a, ha, he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he | he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h | ⟨a, ha, b, hb, ne, w, hop, hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a, ha, b, hb, ne, w, hop, holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl | rfl | ⟨a, ha, ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 64 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl | rfl | ⟨b, hb, eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 64)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea | ea <;> rcases eb with eb | eb <;> rw [ea, eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a, ha, .inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a, ha, .inr rfl⟩))
  have put (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a, ha, b, hb, h, w, hw, .inr (.inr ⟨w, Finset.mem_insert_self .., hz⟩)⟩
  rcases ea with ea | ea <;> rcases eb with eb | eb <;> rw [ea, eb]
  · exact put _ (by simp [basicOps, ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact put _ (by simp [basicOps, ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact put _ (by simp [basicOps, ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact put _ (by simp [basicOps, ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 64) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 64) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 64) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#64)[k.val] = false; simp
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq,
      Bool.and_true, Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
      bit0, Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl | rfl <;> simp only [isBinary, Bool.false_eq_true, ite_false, ite_true,
    action, List.head?_nil, List.head?_cons, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons,
    Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | ⟨t, ht, eq | eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg, Bool.false_eq_true, ite_false] at stepClass
      simpa [binaryCost, neg] using cont av hw stepClass
    · simp only [neg, ite_true] at stepClass
      have len : binaryCost (g :: gs) = binaryCost gs + 1 := by simp [binaryCost, neg]
      rw [len]
      rcases stepClass with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
      · obtain ⟨t, ht, run⟩ := cont av hw existing
        exact ⟨t, ht, Or.inl run⟩
      · obtain ⟨t, ht, run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t, ht, Or.inr ⟨a, ha, b, hb, ne, new, op, run⟩⟩

def rows : List W :=
  [0x0be490dbff1ff1ff, 0x153d262dffe3fe3f, 0x264bcb467ffc7fc7, 0x38927db0bfff8ff8]

def inputs6 : List W :=
  [0x0be490dbff1ff1ff, 0x153d262dffe3fe3f, 0x264bcb467ffc7fc7, 0x38927db0bfff8ff8, 0x38927db0bfff8ff8, ~~~0]

def samplePt (k : Fin 64) : Fin 6 → Bool :=
  fun i => bit k (inputs6.getD i.val 0)

theorem samplePt5 : ∀ k : Fin 64, samplePt k 5 = true := by
  unfold samplePt inputs6 bit
  decide +kernel

def set5 (x : Fin 6 → Bool) (b : Bool) : Fin 6 → Bool :=
  fun i => if i.val = 5 then b else x i

def Indep5 (f : (Fin 6 → Bool) → Bool) : Prop :=
  ∀ x : Fin 6 → Bool, f (set5 x false) = f (set5 x true)

def Pure5 (f : (Fin 6 → Bool) → Bool) : Prop :=
  Indep5 f ∨ (∀ x : Fin 6 → Bool, f x = x 5) ∨ (∀ x : Fin 6 → Bool, f x = !(x 5))

def Synced (u : ((Fin 6 → Bool) → Bool) × W) : Prop :=
  ∀ k : Fin 64, u.1 (samplePt k) = bit k u.2

theorem synced_pos5 {u : ((Fin 6 → Bool) → Bool) × W} (hs : Synced u)
    (hp : ∀ x : Fin 6 → Bool, u.1 x = x 5) : u.2 = ~~~0 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h1 := hs ⟨i, hi⟩
  rw [hp, samplePt5] at h1
  have h2 : (~~~(0 : W))[i] = true := by
    change (BitVec.allOnes 64)[i] = true
    exact BitVec.getElem_allOnes i hi
  rw [h2]
  exact h1.symm

theorem synced_neg5 {u : ((Fin 6 → Bool) → Bool) × W} (hs : Synced u)
    (hn : ∀ x : Fin 6 → Bool, u.1 x = !(x 5)) : u.2 = 0 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h1 := hs ⟨i, hi⟩
  rw [hn, samplePt5] at h1
  change (u.2)[i] = (0 : W)[i]
  simpa [bit] using h1.symm

def evalFn (w : List (((Fin 6 → Bool) → Bool) × W)) (g : Gate) (x : Fin 6 → Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => (w.map (fun u => u.1 x)).getD i false)

theorem getD_fst_eq (w : List (((Fin 6 → Bool) → Bool) × W)) (i : ℕ) (x : Fin 6 → Bool) :
    (w.map (fun u => u.1 x)).getD i false = (w.getD i (fun _ => false, 0)).1 x := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem getD_snd_eq (w : List (((Fin 6 → Bool) → Bool) × W)) (i : ℕ) :
    (w.map Prod.snd).getD i 0 = (w.getD i (fun _ => false, 0)).2 := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem getD_synced (w : List (((Fin 6 → Bool) → Bool) × W)) (hs : ∀ u ∈ w, Synced u) (i : ℕ) :
    Synced (w.getD i (fun _ => false, 0)) := by
  by_cases h : i < w.length
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] using hs _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    intro k; simp [bit]

theorem getD_pure (w : List (((Fin 6 → Bool) → Bool) × W)) (hp : ∀ u ∈ w, Pure5 u.1) (i : ℕ) :
    Pure5 (w.getD i (fun _ => false, 0)).1 := by
  by_cases h : i < w.length
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] using hp _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl (fun _ => rfl)

theorem step_synced (w : List (((Fin 6 → Bool) → Bool) × W)) (hs : ∀ u ∈ w, Synced u)
    (g : Gate) (hg : legal g) : Synced (evalFn w g, action (w.map Prod.snd) g) := by
  intro k
  have hm : w.map (fun u => u.1 (samplePt k)) = (w.map Prod.snd).map (bit k) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u hu
    exact hs u hu k
  have ha := action_spec (w.map Prod.snd) g hg k
  have hl : (step ((w.map Prod.snd).map (bit k)) g).getD w.length false =
      bit k (action (w.map Prod.snd) g) := by
    rw [ha, List.map_append, List.map_cons, List.map_nil]
    have hlen : ((w.map Prod.snd).map (bit k)).length = w.length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    simp
  have hl2 : (step (w.map (fun u => u.1 (samplePt k))) g).getD w.length false = evalFn w g (samplePt k) := by
    unfold step evalFn
    have hlen : (w.map (fun u => u.1 (samplePt k))).length = w.length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    simp
  dsimp only
  rw [← hl2, hm, hl]

theorem pure_not (w : List (((Fin 6 → Bool) → Bool) × W)) (hp : ∀ u ∈ w, Pure5 u.1)
    (g : Gate) (hg : g.op = .not) : Pure5 (evalFn w g) := by
  unfold evalFn
  rw [hg]
  cases h : g.inputs with
  | nil =>
    exact .inl (fun _ => rfl)
  | cons i tl =>
    have hpi := getD_pure w hp i
    have heq : ∀ x, GateOp.not.eval (List.map (fun i => (w.map fun u => u.1 x).getD i false) (i :: tl)) =
        !((w.getD i (fun _ => false, 0)).1 x) := by
      intro x; simp only [GateOp.eval, List.map_cons, List.headD_cons, getD_fst_eq]
    rcases hpi with hi | hi | hi
    · exact .inl (fun x => by dsimp only; rw [heq, heq, hi x])
    · exact .inr (.inr (fun x => by dsimp only; rw [heq, hi x]))
    · exact .inr (.inl (fun x => by dsimp only; rw [heq, hi x, Bool.not_not]))

theorem binary_not_holds_indep (w : List (((Fin 6 → Bool) → Bool) × W)) (av : Finset W)
    (hw : ∀ u ∈ w, holds av u.2) (hs : ∀ u ∈ w, Synced u) (hp : ∀ u ∈ w, Pure5 u.1)
    (g : Gate) (hg : legal g) (hbin : isBinary g = true)
    (hnh : ¬ holds av (action (w.map Prod.snd) g)) : Indep5 (evalFn w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  have hop2 : op = .and ∨ op = .or := by
    rcases hop with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · simp [isBinary] at hbin
  have hand1 : ∀ x : W, x &&& ~~~0 = x := fun x => BitVec.and_allOnes
  have hor0 : ∀ x : W, x ||| (0 : W) = x := fun x => BitVec.or_zero
  have hand0 : ∀ x : W, (0 : W) &&& x = 0 := fun x => BitVec.zero_and
  have hand0r : ∀ x : W, x &&& (0 : W) = 0 := fun x => BitVec.and_zero
  have hand1l : ∀ x : W, ~~~(0 : W) &&& x = x := fun x => BitVec.allOnes_and
  have hor0l : ∀ x : W, (0 : W) ||| x = x := fun x => BitVec.zero_or
  have hor1l : ∀ x : W, ~~~(0 : W) ||| x = ~~~0 := fun x => BitVec.allOnes_or
  have hor1r : ∀ x : W, x ||| ~~~(0 : W) = ~~~0 := fun x => BitVec.or_allOnes
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩
  · exfalso; apply hnh
    rcases hop2 with rfl | rfl <;> simp only [action, List.map_nil, List.foldr_nil]
    · exact .inr (.inl rfl)
    · exact .inl rfl
  · exfalso; apply hnh
    have hi := available_read (w := w.map Prod.snd) (fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact hw u hu) i
    rcases hop2 with rfl | rfl <;> simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hand1, hor0]
    · exact hi
    · exact hi
  · have hwi := available_read (w := w.map Prod.snd) (fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact hw u hu) i
    have hwj := available_read (w := w.map Prod.snd) (fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact hw u hu) j
    have hi0 : (w.getD i (fun _ => false, 0)).2 ≠ 0 := by
      intro hz; apply hnh; rw [← getD_snd_eq] at hz
      rcases hop2 with rfl | rfl <;> simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hand1, hor0, hz, hand0, hor0l]
      · exact .inl rfl
      · exact hwj
    have hi1 : (w.getD i (fun _ => false, 0)).2 ≠ ~~~0 := by
      intro ho; apply hnh; rw [← getD_snd_eq] at ho
      rcases hop2 with rfl | rfl <;> simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hand1, hor0, ho, hand1l, hor1l]
      · exact hwj
      · exact .inr (.inl rfl)
    have hj0 : (w.getD j (fun _ => false, 0)).2 ≠ 0 := by
      intro hz; apply hnh; rw [← getD_snd_eq] at hz
      rcases hop2 with rfl | rfl <;> simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hand1, hor0, hz, hand0r]
      · exact .inl rfl
      · exact hwi
    have hj1 : (w.getD j (fun _ => false, 0)).2 ≠ ~~~0 := by
      intro ho; apply hnh; rw [← getD_snd_eq] at ho
      rcases hop2 with rfl | rfl <;> simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hand1, hor0, ho, hor1r]
      · exact hwi
      · exact .inr (.inl rfl)
    have hpi : Indep5 (w.getD i (fun _ => false, 0)).1 := by
      rcases getD_pure w hp i with h | h | h
      · exact h
      · exact False.elim (hi1 (synced_pos5 (getD_synced w hs i) h))
      · exact False.elim (hi0 (synced_neg5 (getD_synced w hs i) h))
    have hpj : Indep5 (w.getD j (fun _ => false, 0)).1 := by
      rcases getD_pure w hp j with h | h | h
      · exact h
      · exact False.elim (hj1 (synced_pos5 (getD_synced w hs j) h))
      · exact False.elim (hj0 (synced_neg5 (getD_synced w hs j) h))
    intro x
    rcases hop2 with rfl | rfl <;>
      simp only [evalFn, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        List.any_cons, List.any_nil, id_eq, Bool.and_true, Bool.or_false, getD_fst_eq, hpi x, hpj x]
  · simp at cap

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (3903375488 * 2 ^ 32 + 3768631296) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def mk6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 → Bool :=
  fun i => match i.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5

theorem mk6_eta (x : Fin 6 → Bool) : x = mk6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  funext i; fin_cases i <;> rfl

theorem sum6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    (∑ i : Fin 6, if mk6 b0 b1 b2 b3 b4 b5 i then 2 ^ (i : ℕ) else 0) =
      (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) := by
  decide +kernel

theorem target_not_pure : ¬ Pure5 target := by
  rintro (hi | hp | hn)
  · have h := hi (mk6 true true true false false false)
    have h0 : target (set5 (mk6 true true true false false false) false) = false := by
      unfold target set5 mk6; decide +kernel
    have h1 : target (set5 (mk6 true true true false false false) true) = true := by
      unfold target set5 mk6; decide +kernel
    rw [h0, h1] at h; exact Bool.noConfusion h
  · have h := hp (mk6 false false false false false true)
    have h0 : target (mk6 false false false false false true) = false := by
      unfold target mk6; decide +kernel
    rw [h0] at h; exact Bool.noConfusion h
  · have h := hn (mk6 false false false false false false)
    have h0 : target (mk6 false false false false false false) = false := by
      unfold target mk6; decide +kernel
    rw [h0] at h; exact Bool.noConfusion h

theorem sample_ok : ∀ k : Fin 64, target (samplePt k) = bit k (~~~goal) := by
  unfold target samplePt inputs6 bit goal
  decide +kernel

set_option maxRecDepth 8000 in
theorem compile_elim (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List (((Fin 6 → Bool) → Bool) × W)) (av : Finset W)
    (hw : ∀ u ∈ w, holds av u.2) (hs : ∀ u ∈ w, Synced u) (hp : ∀ u ∈ w, Pure5 u.1)
    (he : ∀ x : Fin 6 → Bool, (gs.foldl step (w.map (fun u => u.1 x))).getD out false = target x) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ ∃ c, c + 1 ≤ binaryCost gs ∧ build basicOps t c av := by
  induction gs generalizing w av with
  | nil =>
    exfalso
    apply target_not_pure
    have hEq : target = (w.getD out (fun _ => false, 0)).1 := by
      funext x
      have hx := he x
      simp only [List.foldl_nil, getD_fst_eq] at hx
      exact hx.symm
    rw [hEq]
    exact getD_pure w hp out
  | cons g gs ih =>
    let zf := evalFn w g
    let zv := action (w.map Prod.snd) g
    have hg0 : legal g := hg g (by simp)
    have hgs : ∀ u ∈ gs, legal u := fun u hu => hg u (by simp [hu])
    have hzsync : Synced (zf, zv) := step_synced w hs g hg0
    have hnext : ∀ x : Fin 6 → Bool, (gs.foldl step ((w ++ [(zf, zv)]).map (fun u => u.1 x))).getD out false = target x := by
      intro x
      have hx := he x
      rw [List.foldl_cons] at hx
      simpa only [List.map_append, List.map_cons, List.map_nil, step, zf, evalFn] using hx
    have hsNext : ∀ u ∈ w ++ [(zf, zv)], Synced u := by
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hs u hu
      · exact (List.mem_singleton.mp hu) ▸ hzsync
    cases hbin : isBinary g
    · have hnot : g.op = .not := by
        rcases hg0.1 with h | h | h
        · simp [isBinary, h] at hbin
        · simp [isBinary, h] at hbin
        · exact h
      have hreach := gate_reach (w.map Prod.snd) av
        (fun v hv => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact hw u hu) g hg0
      simp only [hbin, Bool.false_eq_true, ite_false] at hreach
      have hpNext : ∀ u ∈ w ++ [(zf, zv)], Pure5 u.1 := by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hp u hu
        · exact (List.mem_singleton.mp hu) ▸ pure_not w hp g hnot
      have hwNext : ∀ u ∈ w ++ [(zf, zv)], holds av u.2 := by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · exact (List.mem_singleton.mp hu) ▸ hreach
      have hcost : binaryCost (g :: gs) = binaryCost gs := by simp [binaryCost, hbin]
      rw [hcost]
      exact ih hgs (w ++ [(zf, zv)]) av hwNext hsNext hpNext hnext
    · have hcost : binaryCost (g :: gs) = binaryCost gs + 1 := by simp [binaryCost, hbin]
      by_cases hhold : holds av zv
      · have hproj : ∀ k : Fin 64, (gs.foldl step (((w.map Prod.snd) ++ [zv]).map (bit k))).getD out false = bit k (~~~goal) := by
          intro k
          have hm : ((w.map Prod.snd) ++ [zv]).map (bit k) = (w ++ [(zf, zv)]).map (fun u => u.1 (samplePt k)) := by
            rw [List.map_append, List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_cons, List.map_nil]
            congr 1
            · apply List.map_congr_left
              intro u hu
              exact (hs u hu k).symm
            · exact congrArg (fun b => [b]) (hzsync k).symm
          rw [hm, hnext (samplePt k)]
          exact sample_ok k
        have hwNext : ∀ v ∈ (w.map Prod.snd) ++ [zv], holds av v := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact hw u hu
          · exact (List.mem_singleton.mp hv) ▸ hhold
        obtain ⟨t, ht, run⟩ := compile gs out hgs ((w.map Prod.snd) ++ [zv]) av hwNext hproj
        exact ⟨t, ht, binaryCost gs, by omega, run⟩
      · have hind : Indep5 zf := binary_not_holds_indep w av hw hs hp g hg0 hbin hhold
        have hreach := gate_reach (w.map Prod.snd) av
          (fun v hv => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact hw u hu) g hg0
        simp only [hbin, ite_true] at hreach
        rcases hreach with hex | ⟨a, ha, b, hb, hne, new, hop, hnew⟩
        · exact False.elim (hhold hex)
        · have hwNext : ∀ u ∈ w ++ [(zf, zv)], holds (insert new av) u.2 := by
            intro u hu
            rcases List.mem_append.mp hu with hu | hu
            · exact holds_insert (hw u hu)
            · exact (List.mem_singleton.mp hu) ▸ hnew
          have hpNext : ∀ u ∈ w ++ [(zf, zv)], Pure5 u.1 := by
            intro u hu
            rcases List.mem_append.mp hu with hu | hu
            · exact hp u hu
            · exact (List.mem_singleton.mp hu) ▸ .inl hind
          obtain ⟨t, ht, c, hc, run⟩ := ih hgs (w ++ [(zf, zv)]) (insert new av) hwNext hsNext hpNext hnext
          exact ⟨t, ht, c + 1, by omega, Or.inr ⟨a, ha, b, hb, hne, new, hop, run⟩⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : search 6 rows = false := by
  decide +kernel

def initW : List (((Fin 6 → Bool) → Bool) × W) :=
  [(fun x => x 0, 0x0be490dbff1ff1ff),
   (fun x => x 1, 0x153d262dffe3fe3f),
   (fun x => x 2, 0x264bcb467ffc7fc7),
   (fun x => x 3, 0x38927db0bfff8ff8),
   (fun x => x 4, 0x38927db0bfff8ff8),
   (fun x => x 5, ~~~0)]

theorem initW_holds : ∀ u ∈ initW, holds rows.toFinset u.2 := by
  intro u hu
  simp only [initW, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inr ⟨_, by simp [rows], .inl rfl⟩)
  · exact .inr (.inr ⟨_, by simp [rows], .inl rfl⟩)
  · exact .inr (.inr ⟨_, by simp [rows], .inl rfl⟩)
  · exact .inr (.inr ⟨_, by simp [rows], .inl rfl⟩)
  · exact .inr (.inr ⟨_, by simp [rows], .inl rfl⟩)
  · exact .inr (.inl rfl)

theorem initW_synced : ∀ u ∈ initW, Synced u := by
  intro u hu
  simp only [initW, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> intro k <;> rfl

theorem initW_pure : ∀ u ∈ initW, Pure5 u.1 := by
  intro u hu
  simp only [initW, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (fun _ => rfl)
  · exact .inl (fun _ => rfl)
  · exact .inl (fun _ => rfl)
  · exact .inl (fun _ => rfl)
  · exact .inl (fun _ => rfl)
  · exact .inr (.inl (fun _ => rfl))

theorem initW_map (x : Fin 6 → Bool) : initW.map (fun u => u.1 x) = List.ofFn x := by
  simp [initW, List.ofFn_succ]

theorem bound_binaryCost (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) :
    7 < binaryCost gs := by
  by_contra! low
  have he' : ∀ x : Fin 6 → Bool, (gs.foldl step (initW.map (fun u => u.1 x))).getD o false = target x := by
    intro x
    rw [initW_map]
    exact he x
  obtain ⟨t, ht, c, hc, run⟩ := compile_elim gs o hg initW rows.toFinset initW_holds initW_synced initW_pure he'
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a rows.toFinset) :
      build basicOps t b rows.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  have hnd : rows.Nodup := by decide
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 6 rows hnd (lift (by omega) run)))

def solC : Circuit :=
  { gates := [
      ⟨GateOp.and, [1, 5]⟩,
      ⟨GateOp.and, [0, 4]⟩,
      ⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.and, [1, 3]⟩,
      ⟨GateOp.or, [7, 9]⟩,
      ⟨GateOp.or, [2, 8]⟩,
      ⟨GateOp.and, [10, 11]⟩,
      ⟨GateOp.and, [2, 8]⟩,
      ⟨GateOp.or, [12, 13]⟩
    ]
    output := 14 }

theorem solC_mono : Monotone2 solC := by
  intro g hg
  simp only [solC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem solC_eval_mk6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    solC.eval [b0, b1, b2, b3, b4, b5] =
      Nat.testBit (3903375488 * 2 ^ 32 + 3768631296)
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) := by
  decide +kernel

theorem solC_eval : ∀ x : Fin 6 → Bool, solC.eval (List.ofFn x) = target x := by
  intro x
  rw [mk6_eta x]
  have hof : List.ofFn (mk6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [mk6, List.ofFn_succ]
  rw [hof, target, sum6]
  exact solC_eval_mk6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem main_proof (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr
        ⟨g, mem, by simp [isBinary, op]⟩
    have bound := bound_binaryCost C.gates C.output hfan hev
    refine ⟨solC, solC_mono, ?_, solC_eval⟩
    change 9 ≤ s
    have hlen : C.gates.length ≤ s := hsz
    omega
  · refine ⟨C, ?_, hsz, hev⟩
    intro g mem
    obtain ⟨op, cap⟩ := hfan g mem
    exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hasNot ⟨g, mem, eq⟩).elim)), cap⟩

end PEqualNP.Outside.L_meta_83327_aux

theorem PEqualNP.Outside.L_meta_83327 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903375488 * 2 ^ 32 + 3768631296) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903375488 * 2 ^ 32 + 3768631296) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_83327_aux.main_proof
