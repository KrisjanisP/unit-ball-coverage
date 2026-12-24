import Lumii.PlaneCut.Ram.Generator.RawCode

/-! Ordered masks and tape words from a two-pivot direct recipe. -/

namespace MaxCover.RawSpec

open Lumii.PlaneCut Lumii.PlaneCut.Trace Lumii.PlaneCut.Ram
open Generator Masks Pad Reduce

noncomputable section

private def gap : Calc .direct ((Key × Key) × (Key × Key)) :=
  .sub (.mul (.left (.left (.coord 0))) (.left (.right (.coord 0))))
    (.sub (.right (.left (.coord 0))) (.right (.right (.coord 0))))

def recipe : Recipe .direct Key :=
  .pivot (.pivot (.one (.sign .pos gap)))

def test (y u v k : Key) : Bool :=
  decide (0 < k.1 0 * y.1 0 - (u.1 0 - v.1 0))

/-- In each outer block, the fixed inner false gate becomes true. The
remaining gates negate twice and use the square in lexicographic list order. -/
theorem two_pivot_predicates (u v : Key) :
    (recipe.build [u, v]).map Gate.read =
      [fun _ => false,
        fun _ => true, test u u u, test u u v, test u v u, test u v v,
        fun _ => true, test v u u, test v u v, test v v u, test v v v] := by
  simp only [recipe, Recipe.build, List.product_cons, List.nil_product, List.map_cons,
    List.map_nil, List.append_nil, List.nil_append, List.cons_append, Gate.read, Atom.gate,
    Bool.not_false, Bool.not_not, Sign.test, gap, Calc.val]
  rfl

def a : Key := (WithLp.toLp 2 ![(1 : ℝ), 3], 5)
def b : Key := (WithLp.toLp 2 ![(-1 : ℝ), 7], 11)

private theorem a_x : a.1 0 = 1 := rfl
private theorem b_x : b.1 0 = -1 := rfl

theorem keys_distinct : a ≠ b := by
  intro h
  have hx := congrArg (fun k : Key => k.1 0) h
  norm_num [a_x, b_x] at hx

/-- Gates 2 and 7 have the same query and inner pivot `(a, a)`. They
disagree because they capture different outer pivot keys. -/
theorem captured_key_matters :
    ((recipe.build [a, b]).map (fun g => g.read a))[2]? = some true ∧
      ((recipe.build [a, b]).map (fun g => g.read a))[7]? = some false := by
  have h : (recipe.build [a, b]).map (fun g => g.read a) =
      ((recipe.build [a, b]).map Gate.read).map (fun p => p a) := by
    simp only [List.map_map, Function.comp_def]
  rw [h, two_pivot_predicates]
  norm_num [test, a_x, b_x]

/-- Literal rows in emission order, including all three empty masks
and repeated singleton and full masks. -/
theorem two_key_rows :
    recipe.rows [a, b] =
      [[], [a, b], [a], [], [a, b], [a], [a, b], [b], [], [a, b], [b]] := by
  have h : recipe.rows [a, b] = ((recipe.build [a, b]).map Gate.read).map
      (fun p => [a, b].filter p) := by
    simp only [Recipe.rows, List.map_map, Function.comp_def]
  rw [h, two_pivot_predicates]
  norm_num [test, a_x, b_x, List.filter_cons]

/-- `Emits` is only for positive pair counts. At the semantic level the
empty input still produces the outer pivot's leading false mask. -/
theorem empty_rows : recipe.rows [] = [[]] := rfl

private def emptyWord : List ℝ := [0, 1 / 4, 0, 0]
private def bothWord : List ℝ := [3 / 4, 1 / 4, 0, 0]
private def aWord : List ℝ := [1 / 2, 1 / 2, 1, 0]
private def bWord : List ℝ := [1 / 4, 0, 1, 0]

private theorem record_words :
    List.ofFn (record [a, b] []) = emptyWord ∧
      List.ofFn (record [a, b] [a, b]) = bothWord ∧
      List.ofFn (record [a, b] [a]) = aWord ∧
      List.ofFn (record [a, b] [b]) = bWord := by
  have hba := Ne.symm keys_distinct
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [record, Masks.code, binary, Halve.radix, Halve.diff, adjacent, Table.listMixed,
      List.ofFn_succ, emptyWord, bothWord, aWord, bWord, keys_distinct, hba]

/-- Instantiate `rawCode_spec` at one pair. The auxiliary stack starts with
the *last* mask's record; each record itself stays in forward word order.
The key triples and all four protected suffixes survive unchanged. With
11 masks the time bound is `c * (11 * 3)`, and the six suffix words add to
that bound for space. -/
theorem two_key_run :
    let c := (rawCode recipe).2
    (rawCode recipe).1.Runs
      ⟨[4, 2, 13, 17], [1, 3, 5, -1, 7, 11, 19], [23], [29, 31]⟩
      ⟨[15, 2, 13, 17], [1, 3, 5, -1, 7, 11, 19], [23],
        bWord ++ bothWord ++ emptyWord ++ bWord ++ bothWord ++
        aWord ++ bothWord ++ emptyWord ++ aWord ++ bothWord ++ emptyWord ++ [29, 31]⟩
      (c * 33) (c * 33 + 6) := by
  obtain ⟨_, h⟩ := rawCode_spec recipe () [a, b] 1 rfl (by decide)
    4 [13, 17] [19] [23] [29, 31]
  have hrev : (recipe.rows [a, b]).reverse =
      [[b], [a, b], [], [b], [a, b], [a], [a, b], [], [a], [a, b], []] := by
    rw [two_key_rows]
    rfl
  have hkeys : flatten key3 [a, b] ++ [19] = [1, 3, 5, -1, 7, 11, 19] := rfl
  obtain ⟨h0, hab, ha, hb⟩ := record_words
  have hwords :
      flatten (record [a, b]) [[b], [a, b], [], [b], [a, b], [a], [a, b], [], [a], [a, b], []]
          ++ [29, 31] =
        bWord ++ bothWord ++ emptyWord ++ bWord ++ bothWord ++
        aWord ++ bothWord ++ emptyWord ++ aWord ++ bothWord ++ emptyWord ++ [29, 31] := by
    simp only [flatten, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      h0, hab, ha, hb]
  dsimp only at h
  rw [hrev, two_key_rows, hkeys, hwords] at h
  -- Keep the generated ROM and coefficient opaque in these stack reductions.
  generalize rawCode recipe = p at h ⊢
  simpa [frame, Env.words, nil] using h

end
end MaxCover.RawSpec
