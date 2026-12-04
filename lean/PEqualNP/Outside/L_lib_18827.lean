import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18827_aux

def bitSum (k w : Nat) : Nat :=
  ((List.range k).map (fun i => if w.testBit i then 2 else 1)).sum

def cnt (k s d : Nat) : Nat :=
  ((List.range (2 ^ k)).filter fun w => (s + bitSum k w) % 3 == d).length

def dp3 : Nat → Nat → Nat × Nat × Nat
  | 0, d => (if 0 == d then 1 else 0, if 1 == d then 1 else 0, if 2 == d then 1 else 0)
  | k + 1, d =>
    let t := dp3 k d
    (t.2.1 + t.2.2, t.2.2 + t.1, t.1 + t.2.1)

def get3 (t : Nat × Nat × Nat) (s : Nat) : Nat :=
  match s % 3 with
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

lemma bitSum_succ (k w : Nat) :
    bitSum (k + 1) w = bitSum k w + (if w.testBit k then 2 else 1) := by
  simp [bitSum, List.range_succ, List.map_append, List.sum_append]

lemma testBit_add_two_pow_lt {k w i : Nat} (hi : i < k) :
    (w + 2 ^ k).testBit i = w.testBit i := by
  have hk : k = i + 1 + (k - i - 1) := by omega
  have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
    conv_lhs => rw [hk]
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow]
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  rw [Nat.add_mul_div_left _ _ hpos]
  have hmod : (w / 2 ^ i + 2 * 2 ^ (k - i - 1)) % 2 = (w / 2 ^ i) % 2 := by omega
  rw [hmod]

lemma testBit_add_two_pow_self {k w : Nat} (hw : w < 2 ^ k) :
    (w + 2 ^ k).testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : (w + 2 ^ k) / 2 ^ k = 1 := by
    rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hw]
  rw [hdiv]
  rfl

lemma bitSum_add_two_pow {k w : Nat} :
    bitSum k (w + 2 ^ k) = bitSum k w := by
  unfold bitSum
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [testBit_add_two_pow_lt hi]

lemma range_two_pow_succ (k : Nat) :
    List.range (2 ^ (k + 1)) = List.range (2 ^ k) ++ (List.range (2 ^ k)).map (fun w => w + 2 ^ k) := by
  have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  rw [h1, List.range_add]
  congr 1
  apply List.map_congr_left
  intro w _
  omega

lemma cnt_succ (k s d : Nat) :
    cnt (k + 1) s d = cnt k ((s + 1) % 3) d + cnt k ((s + 2) % 3) d := by
  unfold cnt
  rw [range_two_pow_succ, List.filter_append, List.length_append, List.filter_map, List.length_map]
  have hL :
      (List.range (2 ^ k)).filter (fun w => (s + bitSum (k + 1) w) % 3 == d) =
      (List.range (2 ^ k)).filter (fun w => ((s + 1) % 3 + bitSum k w) % 3 == d) := by
    apply List.filter_congr
    intro w hw
    rw [List.mem_range] at hw
    rw [bitSum_succ, Nat.testBit_lt_two_pow hw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmod : (s + (bitSum k w + 1)) % 3 = ((s + 1) % 3 + bitSum k w) % 3 := by omega
    rw [hmod]
  have hR :
      (List.range (2 ^ k)).filter ((fun w => (s + bitSum (k + 1) w) % 3 == d) ∘ (fun w => w + 2 ^ k)) =
      (List.range (2 ^ k)).filter (fun w => ((s + 2) % 3 + bitSum k w) % 3 == d) := by
    apply List.filter_congr
    intro w hw
    rw [List.mem_range] at hw
    simp only [Function.comp_apply]
    rw [bitSum_succ, bitSum_add_two_pow, testBit_add_two_pow_self hw]
    simp only [↓reduceIte]
    have hmod : (s + (bitSum k w + 2)) % 3 = ((s + 2) % 3 + bitSum k w) % 3 := by omega
    rw [hmod]
  rw [hL, hR]

lemma cnt_eq_dp3 (k : Nat) : ∀ s d, cnt k s d = get3 (dp3 k d) s := by
  induction k with
  | zero =>
    intro s d
    have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases hmod with h | h | h
    · by_cases hd : d = 0
      · subst hd; simp [cnt, bitSum, dp3, get3, h]
      · simp [cnt, bitSum, dp3, get3, h, Ne.symm hd]
    · by_cases hd : d = 1
      · subst hd; simp [cnt, bitSum, dp3, get3, h]
      · simp [cnt, bitSum, dp3, get3, h, Ne.symm hd]
    · by_cases hd : d = 2
      · subst hd; simp [cnt, bitSum, dp3, get3, h]
      · simp [cnt, bitSum, dp3, get3, h, Ne.symm hd]
  | succ k ih =>
    intro s d
    rw [cnt_succ, ih ((s + 1) % 3) d, ih ((s + 2) % 3) d]
    have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases hmod with h | h | h
    · have h1 : (s + 1) % 3 = 1 := by omega
      have h2 : (s + 2) % 3 = 2 := by omega
      simp [dp3, get3, h, h1, h2]
    · have h1 : (s + 1) % 3 = 2 := by omega
      have h2 : (s + 2) % 3 = 0 := by omega
      simp [dp3, get3, h, h1, h2]
    · have h1 : (s + 1) % 3 = 0 := by omega
      have h2 : (s + 2) % 3 = 1 := by omega
      simp [dp3, get3, h, h1, h2]

end PEqualNP.Outside.L_lib_18827_aux

theorem PEqualNP.Outside.L_lib_18827 : (let blocks : List (List (Nat × Nat)) := [[(2,2),(4,2),(5,2)],[(2,1),(5,2),(5,2),(5,2)]]; let colors := List.range 3; let pathCount := fun (e : Nat × Nat) (d : Nat) => ((List.range (2 ^ (e.1-1))).filter fun w => (e.2 + ((List.range (e.1-1)).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 == d).length; let tab := blocks.map (fun b => colors.map (fun d => (b.map (fun e => pathCount e d)).prod)); let atDelta := fun (b x y : Nat) => (tab.getD b []).getD ((y + 3 - x) % 3) 0; let ways := fun (y : Nat) => colors.map (fun m => atDelta 0 0 m * atDelta 1 m y); colors.map (fun y => (ways y).sum) = [5115,1875,3240] ∧ colors.map (fun y => ((ways y).filter (fun v => v != 0)).length) = [2,1,1]) := by
  have hpc : ∀ (e : Nat × Nat) (d : Nat),
      ((List.range (2 ^ (e.1 - 1))).filter fun w =>
        (e.2 + ((List.range (e.1 - 1)).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 == d).length =
      PEqualNP.Outside.L_lib_18827_aux.get3 (PEqualNP.Outside.L_lib_18827_aux.dp3 (e.1 - 1) d) e.2 :=
    fun e d => PEqualNP.Outside.L_lib_18827_aux.cnt_eq_dp3 (e.1 - 1) e.2 d
  dsimp only
  simp only [hpc]
  decide
