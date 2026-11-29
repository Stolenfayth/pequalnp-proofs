import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_78374__k11

abbrev Forest := Nat → Nat × Nat

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
abbrev CutCheck := RowState → Bool

def rootWords (base : List Word) (token : Nat) : List Word :=
  List.rec (motive := fun _ => Nat → List Word) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Word) (fuel token : Nat) : RowState :=
  (fuel, rootWords base token, [])

def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : RowState) : Option RowState :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

abbrev Bound := Nat × List Word × Nat × Word

def stockWord (mask : Nat) (stock : List Word) (needed : List Word) (word : Word) : List Word :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Word) (history : List (Word × Word × Word)) :
    List Word :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Word) (w a b : Word) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Word} {out : Word} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Word} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Word} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : Bound} {bounds : List Bound}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Word} {word : Word}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Word} {word : Word}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Word} {word : Word}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Word} {bank : List Word}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Word} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Word}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem gateBuildsIndex {mask : Nat} (bank values : List Word)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Word}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Word}

def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Word)) (a : Word), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Word} {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Word)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Word)} {z : Word} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha



def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Word}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Word}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Word}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Word} {ws : List Word} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Word) (ws : List Word) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x : Word} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Word} {U : Finset Word} {ws : List Word}
    {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : RowState := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Word} {d : Bool} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Word} {state : RowState}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Word) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Word) (S : Finset Word) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Word}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Word} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m

theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Word} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Word} {k t s} (run : LiveWord mask goal k t s) (m : Word) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Word} {v : Word} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Word} {v a b : Word}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Word}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Word) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Word} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : RowState} {bound : Bound}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List Bound} {state : RowState}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

abbrev PointWire (rows : Nat) := Fin rows → Bool

def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : PointWire rows) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Word) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Word}
    {src dst : Word} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Word} {src dst : Word} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List Bound}
    {source destination : Bound} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Word) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Word) (D D' : Finset Word) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Word) (ws : Finset Word) : Prop :=
  ∃ f : Nat → Nat → Word,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2


theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

abbrev Witness := Word × Nat × Nat

def witnessWord (w : Witness) : Word := w.1

def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Word} {entry : Witness} {S : Finset Word} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Word} {witnesses : List Witness} {S : Finset Word} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Word} {witnesses : List Witness} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map witnessWord).toFinset.card - 1) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  omega

theorem essentialLift {stock cutStock : List Word} {witnesses : List Witness} {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : Lower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuild live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := buildableWords built starts
  have lower := known ys built' out
  omega

def unpackWitnesses (stock : List Word) (codes : List Nat) : List Witness :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep

def mixStep (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : WordMoveStep) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : WordMove) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Word} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Word} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Word} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Word} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Word} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Word} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Word} {v : Word} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

abbrev RowChart := { rows : List Nat // rows.length = 24 }

def chartRow (chart : RowChart) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Word) (rows : List Nat) : Word :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Word) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : RowChart) (w : Word) : Word := chartBits w chart.val

def ChartOK (goal : Word) (chart : RowChart) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Word) (chart : Option RowChart) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Word} {chart : Option RowChart}
    (ok : chartCheck goal chart = true) (c : RowChart) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : RowChart) (w : Word) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Word} {chart : RowChart} {ws : List Word}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Word} {chart : RowChart} {ws : List Word} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Word).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Word) (cont : List Word → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Word) (state : RowState) (bound : Bound) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Word) (bounds : List Bound) (state : RowState) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink

def dagAllowedRoot (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Word) (stock : List Word) (fuel : Nat) (forest : Forest)
    (i : Nat) : Option RowState :=
  (Nat.rec (motive := fun _ => Nat → Option RowState) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (links : DagLinks) (parent token : Nat) (state : RowState) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Word) : Word → Word → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Word} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Word} {positive negative : Word}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Word} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Word} {ws : List Word} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

abbrev DagSample := Nat × Nat
abbrev DagSignals := Word × Word
abbrev DagCounts := Word × Word × Word

def dagForceCache (tags : List DagSignals) (use : List DagSignals → Bool) : Bool :=
  (List.rec (motive := fun _ => (List DagSignals → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List DagSignals) (use : List DagSignals → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Word) (tag : DagSignals) : Word :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : DagCounts) (column : Word) : DagCounts :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : Bool :=
  (List.rec (motive := fun _ => (DagCounts → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Word) : Nat :=
  (Nat.rec (motive := fun _ => Word → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : DagSample) (full : Word) (normal tight : DagCounts)
    (x y out : DagSignals) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Word) (directed : Bool) (ws : List Word) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Word} {ws : List Word} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Word) (chart : Option RowChart)
    (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Word) (op keep x y : Nat) : List Word :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Word) : Word :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

abbrev DagTagged := Word × DagSignals

def dagTagBases (stock : List Word) (positive negative width : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List DagTagged) (token : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Word) (bank : List DagTagged) : List DagTagged :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : DagTagged) (bank : List DagTagged) : List DagTagged :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Word) (bank : List DagTagged) : List DagTagged :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Word) (root : List DagTagged) (fuel : Nat) (forest : Forest)
    (i : Nat) : List DagSignals :=
  let tags := (Nat.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Word) : Word :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Word :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Word :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Word) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Word} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Word} {ws : List Word} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (links : DagLinks)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (witnesses : List Witness) (reference : Nat → RowState → Bool) (stock : List Word)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {state : RowState}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Word) (ws : List Word) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Word) (ws : List Word) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : RowState}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Word} {x w : Word} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Word} (nd : ws.Nodup) (keep : Bool) (x : Word) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Word} {ws : List Word} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : RowState}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Word).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {ref : Nat → RowState → Bool} {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem readWordMasked {mask : Word} {ws : List Word}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : RowState}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)

def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Word} {entry : DagMoveRecord width}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Word} {cert : List (DagMoveRecord width)}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem dagAllNodes {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {cut : CutCheck} {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : RowState := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    {bounds : List Bound} {witnesses : List Witness}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : RowState) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    DagLinks := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option DagLink) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def projectDAGStock (mask : Word) (source : List Word) (indices : List Nat) : List Word :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Word} {old new : List Word} {rename : Word → Word}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Word) (move : WordMove) (word : Word) : Word :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Word) (move : WordMove) : Nat → Word → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Word) (move : WordMove) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Word) (move : WordMove) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Word} {move : WordMove} {n : Nat} {occupied : Word}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Word} {move : WordMove} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def dagShiftCheck (width mask goal oldMask oldGoal : Word) (stock old : List Word) (move : WordMove) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Word} {stock old : List Word} {min : Nat}
    (move : WordMove) (origin : Lower oldMask old oldGoal min)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    Lower mask stock goal min := by
  simp only [dagShiftCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩ := ok
  obtain ⟨andG,orG,xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  apply lowerMap (dagShift mask move) zero masks (fun w => by rw [xorG,masks]) andG orG (suppliesOfCheck supply)
  rwa [goals]

def moveSchedule (stages : Array WordMoveStep) (indices : List Nat) : WordMove :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Word}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let y : Fin n → Bool := fun k => j.testBit k.val
    have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
      beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
    have hfg : goal.getLsbD j = f y :=
      beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
    have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
    have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (List.ofFn y)).getD C.output false = f y at hevj
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega


def sBase : List Word := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def targetWord : Word := 0xeeeaeae8eeaaea80

def p0b3a4aMask : Word := 0xaa000000aa
abbrev p0b3a4aGoal : Word := targetWord &&& p0b3a4aMask
def p0b3a4aStock := projectDAGStock p0b3a4aMask sBase [1, 2, 5]
def p0b3a4aFact : Bound := (p0b3a4aMask,p0b3a4aStock,4,p0b3a4aGoal)
def p0b3a4aWitnesses := unpackWitnesses p0b3a4aStock [3589, 265731, 542211]
def p0b3a4aCuts : List Bound := []
def p0b3a4aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0b3a4aData : Forest := fun i => decodeNode 1 4 0xe i
def p0b3a4aStates := dagTrace p0b3a4aMask p0b3a4aStock 3 p0b3a4aData
def p0b3a4aMoveCert : List (DagMoveRecord 256) := []
def p0b3a4aMoves := dagMoves p0b3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a4aAutos : DagMovesOK p0b3a4aMask p0b3a4aGoal 256 p0b3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0b3a4aSample : DagSample := (0x1089406230281c0a251088c0607,6)
def p0b3a4aTags := dagTraceTags p0b3a4aMask 6 (dagTagBases p0b3a4aStock 0x36b5b 0x22311 6) 3 p0b3a4aData
def p0b3a4aCheck := dagCheckNode p0b3a4aMask p0b3a4aGoal none (dagKnownCloses p0b3a4aGoal p0b3a4aCuts) 1 p0b3a4aStates p0b3a4aMoves p0b3a4aLinks p0b3a4aSample p0b3a4aTags
def p0b3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0b3a4aStock 3 token
  !dagAllowedRoot p0b3a4aWitnesses s.2.1 || dagLocal p0b3a4aMask p0b3a4aGoal none (dagKnownCloses p0b3a4aGoal p0b3a4aCuts) s ||
  dagRef 1 p0b3a4aStates p0b3a4aMoves p0b3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a4aRootAll_0 : treeBlock 0 8 p0b3a4aRootAt = true := by decide +kernel
theorem p0b3a4aRootAll : treeBlock 0 8 p0b3a4aRootAt = true := p0b3a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a4aNodeAll_0 : treeBlock 0 1 p0b3a4aCheck = true := by decide +kernel
theorem p0b3a4aNodeAll : treeBlock 0 1 p0b3a4aCheck = true := p0b3a4aNodeAll_0
theorem p0b3a4aRoots : dagCheckRoots p0b3a4aMask p0b3a4aGoal none (dagKnownCloses p0b3a4aGoal p0b3a4aCuts) p0b3a4aWitnesses (dagRef 1 p0b3a4aStates p0b3a4aMoves p0b3a4aLinks 0) p0b3a4aStock 3 = true := p0b3a4aRootAll
theorem p0b3a4aKnown : Known p0b3a4aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a4aLower : Lower p0b3a4aMask p0b3a4aStock p0b3a4aGoal 4 := by
  apply lowerDag _ _ _ _ p0b3a4aAutos _ _ _ p0b3a4aKnown _ p0b3a4aRoots p0b3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1b3a4aMask : Word := 0xcc000000cc
abbrev p1b3a4aGoal : Word := targetWord &&& p1b3a4aMask
def p1b3a4aStock := projectDAGStock p1b3a4aMask sBase [0, 2, 5]
def p1b3a4aFact : Bound := (p1b3a4aMask,p1b3a4aStock,4,p1b3a4aGoal)
def p1b3a4aWitnesses := unpackWitnesses p1b3a4aStock [3590, 265731, 542211]
def p1b3a4aCuts : List Bound := []
def p1b3a4aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p1b3a4aData : Forest := fun i => decodeNode 1 4 0xe i
def p1b3a4aStates := dagTrace p1b3a4aMask p1b3a4aStock 3 p1b3a4aData
def p1b3a4aMoveCert : List (DagMoveRecord 256) := []
def p1b3a4aMoves := dagMoves p1b3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3a4aAutos : DagMovesOK p1b3a4aMask p1b3a4aGoal 256 p1b3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p1b3a4aSample : DagSample := (0x1109806230301c0c261108c0607,6)
def p1b3a4aTags := dagTraceTags p1b3a4aMask 6 (dagTagBases p1b3a4aStock 0x36b5b 0x22311 6) 3 p1b3a4aData
def p1b3a4aCheck := dagCheckNode p1b3a4aMask p1b3a4aGoal none (dagKnownCloses p1b3a4aGoal p1b3a4aCuts) 1 p1b3a4aStates p1b3a4aMoves p1b3a4aLinks p1b3a4aSample p1b3a4aTags
def p1b3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p1b3a4aStock 3 token
  !dagAllowedRoot p1b3a4aWitnesses s.2.1 || dagLocal p1b3a4aMask p1b3a4aGoal none (dagKnownCloses p1b3a4aGoal p1b3a4aCuts) s ||
  dagRef 1 p1b3a4aStates p1b3a4aMoves p1b3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3a4aRootAll_0 : treeBlock 0 8 p1b3a4aRootAt = true := by decide +kernel
theorem p1b3a4aRootAll : treeBlock 0 8 p1b3a4aRootAt = true := p1b3a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3a4aNodeAll_0 : treeBlock 0 1 p1b3a4aCheck = true := by decide +kernel
theorem p1b3a4aNodeAll : treeBlock 0 1 p1b3a4aCheck = true := p1b3a4aNodeAll_0
theorem p1b3a4aRoots : dagCheckRoots p1b3a4aMask p1b3a4aGoal none (dagKnownCloses p1b3a4aGoal p1b3a4aCuts) p1b3a4aWitnesses (dagRef 1 p1b3a4aStates p1b3a4aMoves p1b3a4aLinks 0) p1b3a4aStock 3 = true := p1b3a4aRootAll
theorem p1b3a4aKnown : Known p1b3a4aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3a4aLower : Lower p1b3a4aMask p1b3a4aStock p1b3a4aGoal 4 := by
  apply lowerDag _ _ _ _ p1b3a4aAutos _ _ _ p1b3a4aKnown _ p1b3a4aRoots p1b3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p2b3a4aMask : Word := 0xf0000000f0
abbrev p2b3a4aGoal : Word := targetWord &&& p2b3a4aMask
def p2b3a4aStock := projectDAGStock p2b3a4aMask sBase [0, 1, 5]
def p2b3a4aFact : Bound := (p2b3a4aMask,p2b3a4aStock,4,p2b3a4aGoal)
def p2b3a4aWitnesses := unpackWitnesses p2b3a4aStock [3590, 265733, 543237]
def p2b3a4aCuts : List Bound := []
def p2b3a4aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p2b3a4aData : Forest := fun i => decodeNode 1 4 0xe i
def p2b3a4aStates := dagTrace p2b3a4aMask p2b3a4aStock 3 p2b3a4aData
def p2b3a4aMoveCert : List (DagMoveRecord 256) := []
def p2b3a4aMoves := dagMoves p2b3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a4aAutos : DagMovesOK p2b3a4aMask p2b3a4aGoal 256 p2b3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p2b3a4aSample : DagSample := (0x120980a250301c0c26120940a07,6)
def p2b3a4aTags := dagTraceTags p2b3a4aMask 6 (dagTagBases p2b3a4aStock 0x36b5b 0x22311 6) 3 p2b3a4aData
def p2b3a4aCheck := dagCheckNode p2b3a4aMask p2b3a4aGoal none (dagKnownCloses p2b3a4aGoal p2b3a4aCuts) 1 p2b3a4aStates p2b3a4aMoves p2b3a4aLinks p2b3a4aSample p2b3a4aTags
def p2b3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p2b3a4aStock 3 token
  !dagAllowedRoot p2b3a4aWitnesses s.2.1 || dagLocal p2b3a4aMask p2b3a4aGoal none (dagKnownCloses p2b3a4aGoal p2b3a4aCuts) s ||
  dagRef 1 p2b3a4aStates p2b3a4aMoves p2b3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a4aRootAll_0 : treeBlock 0 8 p2b3a4aRootAt = true := by decide +kernel
theorem p2b3a4aRootAll : treeBlock 0 8 p2b3a4aRootAt = true := p2b3a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a4aNodeAll_0 : treeBlock 0 1 p2b3a4aCheck = true := by decide +kernel
theorem p2b3a4aNodeAll : treeBlock 0 1 p2b3a4aCheck = true := p2b3a4aNodeAll_0
theorem p2b3a4aRoots : dagCheckRoots p2b3a4aMask p2b3a4aGoal none (dagKnownCloses p2b3a4aGoal p2b3a4aCuts) p2b3a4aWitnesses (dagRef 1 p2b3a4aStates p2b3a4aMoves p2b3a4aLinks 0) p2b3a4aStock 3 = true := p2b3a4aRootAll
theorem p2b3a4aKnown : Known p2b3a4aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a4aLower : Lower p2b3a4aMask p2b3a4aStock p2b3a4aGoal 4 := by
  apply lowerDag _ _ _ _ p2b3a4aAutos _ _ _ p2b3a4aKnown _ p2b3a4aRoots p2b3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p3a4a5bMask : Word := 0xff00000000
abbrev p3a4a5bGoal : Word := targetWord &&& p3a4a5bMask
def p3a4a5bStock := projectDAGStock p3a4a5bMask sBase [0, 1, 2]
def p3a4a5bFact : Bound := (p3a4a5bMask,p3a4a5bStock,4,p3a4a5bGoal)
def p3a4a5bWitnesses := unpackWitnesses p3a4a5bStock [17954, 280097, 543265]
def p3a4a5bCuts : List Bound := []
def p3a4a5bLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p3a4a5bData : Forest := fun i => decodeNode 1 4 0xe i
def p3a4a5bStates := dagTrace p3a4a5bMask p3a4a5bStock 3 p3a4a5bData
def p3a4a5bMoveCert : List (DagMoveRecord 256) := []
def p3a4a5bMoves := dagMoves p3a4a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4a5bAutos : DagMovesOK p3a4a5bMask p3a4a5bGoal 256 p3a4a5bMoves := dagMovesOfCheck (by decide +kernel)
def p3a4a5bSample : DagSample := (0x1209842251108c4426120944223,6)
def p3a4a5bTags := dagTraceTags p3a4a5bMask 6 (dagTagBases p3a4a5bStock 0x36b5b 0x22311 6) 3 p3a4a5bData
def p3a4a5bCheck := dagCheckNode p3a4a5bMask p3a4a5bGoal none (dagKnownCloses p3a4a5bGoal p3a4a5bCuts) 1 p3a4a5bStates p3a4a5bMoves p3a4a5bLinks p3a4a5bSample p3a4a5bTags
def p3a4a5bRootAt (token : Nat) : Bool :=
  let s := rootState p3a4a5bStock 3 token
  !dagAllowedRoot p3a4a5bWitnesses s.2.1 || dagLocal p3a4a5bMask p3a4a5bGoal none (dagKnownCloses p3a4a5bGoal p3a4a5bCuts) s ||
  dagRef 1 p3a4a5bStates p3a4a5bMoves p3a4a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4a5bRootAll_0 : treeBlock 0 8 p3a4a5bRootAt = true := by decide +kernel
theorem p3a4a5bRootAll : treeBlock 0 8 p3a4a5bRootAt = true := p3a4a5bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4a5bNodeAll_0 : treeBlock 0 1 p3a4a5bCheck = true := by decide +kernel
theorem p3a4a5bNodeAll : treeBlock 0 1 p3a4a5bCheck = true := p3a4a5bNodeAll_0
theorem p3a4a5bRoots : dagCheckRoots p3a4a5bMask p3a4a5bGoal none (dagKnownCloses p3a4a5bGoal p3a4a5bCuts) p3a4a5bWitnesses (dagRef 1 p3a4a5bStates p3a4a5bMoves p3a4a5bLinks 0) p3a4a5bStock 3 = true := p3a4a5bRootAll
theorem p3a4a5bKnown : Known p3a4a5bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4a5bLower : Lower p3a4a5bMask p3a4a5bStock p3a4a5bGoal 4 := by
  apply lowerDag _ _ _ _ p3a4a5bAutos _ _ _ p3a4a5bKnown _ p3a4a5bRoots p3a4a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p3a4aMask : Word := 0xff000000ff
abbrev p3a4aGoal : Word := targetWord &&& p3a4aMask
def p3a4aStock := projectDAGStock p3a4aMask sBase [0, 1, 2, 5]
def p3a4aFact : Bound := (p3a4aMask,p3a4aStock,7,p3a4aGoal)
def p3a4aWitnesses := unpackWitnesses p3a4aStock [3590, 265733, 527875, 804355]
def p3a4aCuts : List Bound := [p0b3a4aFact, p1b3a4aFact, p2b3a4aFact, p3a4a5bFact]
def p3a4aLinks : DagLinks := dagLookupLinks 0x9a1342684d09a134260cc0963286504a094128248c819011c630c518a114220c3184304608410821042084107c6ddda1ad74ce8cce39571ce2cc0d001 0x2a630a98c2a930a4cc28324a4cc27324a64c283309cc9286309d892592c79880d31499882433188c960319700c5902558066592c75880c314924c6162680c9a33146c0c54019400362932858ca03327cc5180254c064f00d7a4b1d6202cc51c9316d8c5732648c69602640069a008664c986255ccc9131a580c8f01a5402146324d899233244c9900323c098e008364b0c6202cc50a92c2589c86201cc9c631b14c5040270c06c200f04020000f 11 4 12 6 0 5
def p3a4aData : Forest := fun i => decodeNode 6 18 0x24c22930618c1362449880a92c264c48314224c876321ccc873141e4b066201a4c45631140205932118944332100c84008118c836260ccc833260c0c830260c020392c0988023140a4b0162705880132704c6c13140409c101b0403c10080403c0 i
def p3a4aStates := dagTrace p3a4aMask p3a4aStock 6 p3a4aData
def p3a4aMoveCert : List (DagMoveRecord 256) := []
def p3a4aMoves := dagMoves p3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aAutos : DagMovesOK p3a4aMask p3a4aGoal 256 p3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p3a4aSample : DagSample := (0x1209842251108c0c260188c0a071209444260301c0a251088c0607,12)
def p3a4aTags := dagTraceTags p3a4aMask 12 (dagTagBases p3a4aStock 0xfb6d7dbdb6ef 0xe3296c3994c7 12) 6 p3a4aData
def p3a4aCheck := dagCheckNode p3a4aMask p3a4aGoal none (dagKnownCloses p3a4aGoal p3a4aCuts) 43 p3a4aStates p3a4aMoves p3a4aLinks p3a4aSample p3a4aTags
def p3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p3a4aStock 6 token
  !dagAllowedRoot p3a4aWitnesses s.2.1 || dagLocal p3a4aMask p3a4aGoal none (dagKnownCloses p3a4aGoal p3a4aCuts) s ||
  dagRef 43 p3a4aStates p3a4aMoves p3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aRootAll_0 : treeBlock 0 16 p3a4aRootAt = true := by decide +kernel
theorem p3a4aRootAll : treeBlock 0 16 p3a4aRootAt = true := p3a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_0 : treeBlock 0 8 p3a4aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_8 : treeBlock 8 8 p3a4aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_16 : treeBlock 16 8 p3a4aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_24 : treeBlock 24 8 p3a4aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_32 : treeBlock 32 8 p3a4aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_40 : treeBlock 40 3 p3a4aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_m1_0 : treeBlock 0 16 p3a4aCheck = true := @treeBlock_merge 0 8 8 p3a4aCheck p3a4aNodeAll_0 p3a4aNodeAll_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_m1_16 : treeBlock 16 16 p3a4aCheck = true := @treeBlock_merge 16 8 8 p3a4aCheck p3a4aNodeAll_16 p3a4aNodeAll_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_m1_32 : treeBlock 32 11 p3a4aCheck = true := @treeBlock_merge 32 8 3 p3a4aCheck p3a4aNodeAll_32 p3a4aNodeAll_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_m2_0 : treeBlock 0 32 p3a4aCheck = true := @treeBlock_merge 0 16 16 p3a4aCheck p3a4aNodeAll_m1_0 p3a4aNodeAll_m1_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_m3_0 : treeBlock 0 43 p3a4aCheck = true := @treeBlock_merge 0 32 11 p3a4aCheck p3a4aNodeAll_m2_0 p3a4aNodeAll_m1_32
theorem p3a4aNodeAll : treeBlock 0 43 p3a4aCheck = true := p3a4aNodeAll_m3_0
theorem p3a4aRoots : dagCheckRoots p3a4aMask p3a4aGoal none (dagKnownCloses p3a4aGoal p3a4aCuts) p3a4aWitnesses (dagRef 43 p3a4aStates p3a4aMoves p3a4aLinks 0) p3a4aStock 6 = true := p3a4aRootAll
theorem p3a4aKnown : Known p3a4aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3a4a5bLower) p2b3a4aLower) p1b3a4aLower) p0b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aLower : Lower p3a4aMask p3a4aStock p3a4aGoal 7 := by
  apply lowerDag _ _ _ _ p3a4aAutos _ _ _ p3a4aKnown _ p3a4aRoots p3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p3a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p3aMask : Word := 0xff00ff00ff00ff
abbrev p3aGoal : Word := targetWord &&& p3aMask
def p3aStock := projectDAGStock p3aMask sBase [0, 1, 2, 4, 5]
def p3aFact : Bound := (p3aMask,p3aStock,8,p3aGoal)
def p3aWitnesses := unpackWitnesses p3aStock [3590, 265733, 527875, 795137, 1066499]
def p3aCuts : List Bound := [p3a4aFact]
def p3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p3aData : Forest := fun _ => (0,0)
def p3aStates := dagTrace p3aMask p3aStock 7 p3aData
def p3aMoveCert : List (DagMoveRecord 256) := []
def p3aMoves := dagMoves p3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3aAutos : DagMovesOK p3aMask p3aGoal 256 p3aMoves := dagMovesOfCheck (by decide +kernel)
def p3aSample : DagSample := (0,0)
def p3aTags : Nat → List DagSignals := fun _ => []
def p3aCheck := dagCheckNode p3aMask p3aGoal none (dagKnownCloses p3aGoal p3aCuts) 0 p3aStates p3aMoves p3aLinks p3aSample p3aTags
def p3aRootAt (token : Nat) : Bool :=
  let s := rootState p3aStock 7 token
  !dagAllowedRoot p3aWitnesses s.2.1 || dagLocal p3aMask p3aGoal none (dagKnownCloses p3aGoal p3aCuts) s ||
  dagRef 0 p3aStates p3aMoves p3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3aRootAll_0 : treeBlock 0 32 p3aRootAt = true := by decide +kernel
theorem p3aRootAll : treeBlock 0 32 p3aRootAt = true := p3aRootAll_0
theorem p3aNodeAll : treeBlock 0 0 p3aCheck = true := rfl
theorem p3aRoots : dagCheckRoots p3aMask p3aGoal none (dagKnownCloses p3aGoal p3aCuts) p3aWitnesses (dagRef 0 p3aStates p3aMoves p3aLinks 0) p3aStock 7 = true := p3aRootAll
theorem p3aKnown : Known p3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3aLower : Lower p3aMask p3aStock p3aGoal 8 := by
  apply lowerDag _ _ _ _ p3aAutos _ _ _ p3aKnown _ p3aRoots p3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2a5bMask : Word := 0xf0f0f0f00000000
abbrev p2a5bGoal : Word := targetWord &&& p2a5bMask
def p2a5bStock := projectDAGStock p2a5bMask sBase [0, 1, 3, 4]
def p2a5bFact : Bound := (p2a5bMask,p2a5bStock,6,p2a5bGoal)
def p2a5bWitnesses := unpackWitnesses p2a5bStock [17954, 280097, 545313, 811553]
def p2a5bCuts : List Bound := []
def p2a5bLinks : DagLinks := dagLookupLinks 0x2b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0541a43406804e198328640c618c1106013c2704d09812c2580a841a001 0x150089189249345402233248d8d22318898a15008858c203307c0a1e01c764c1c3246c0d1a01c658c186245c0d1602854021492d4e4b1262b4589d06213d880e32b34c9cc31f2cc6ca31524c50802b1c09c601f1406c40130c03c200904020000f 11 5 12 6 0 6
def p2a5bData : Forest := fun i => decodeNode 5 17 0x126926347314318c126609028400e224c0e6487034300e198c0ac485034201410020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def p2a5bStates := dagTrace p2a5bMask p2a5bStock 5 p2a5bData
def p2a5bMoveCert : List (DagMoveRecord 256) := []
def p2a5bMoves := dagMoves p2a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bAutos : DagMovesOK p2a5bMask p2a5bGoal 256 p2a5bMoves := dagMovesOfCheck (by decide +kernel)
def p2a5bSample : DagSample := (0x70391108c7029190e84223190c4543a108a4703a108c45423,11)
def p2a5bTags := dagTraceTags p2a5bMask 11 (dagTagBases p2a5bStock 0x96d6716af6b 0xb494555884a 11) 5 p2a5bData
def p2a5bCheck := dagCheckNode p2a5bMask p2a5bGoal none (dagKnownCloses p2a5bGoal p2a5bCuts) 37 p2a5bStates p2a5bMoves p2a5bLinks p2a5bSample p2a5bTags
def p2a5bRootAt (token : Nat) : Bool :=
  let s := rootState p2a5bStock 5 token
  !dagAllowedRoot p2a5bWitnesses s.2.1 || dagLocal p2a5bMask p2a5bGoal none (dagKnownCloses p2a5bGoal p2a5bCuts) s ||
  dagRef 37 p2a5bStates p2a5bMoves p2a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bRootAll_0 : treeBlock 0 16 p2a5bRootAt = true := by decide +kernel
theorem p2a5bRootAll : treeBlock 0 16 p2a5bRootAt = true := p2a5bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bNodeAll_0 : treeBlock 0 8 p2a5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bNodeAll_8 : treeBlock 8 8 p2a5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bNodeAll_16 : treeBlock 16 8 p2a5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bNodeAll_24 : treeBlock 24 8 p2a5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bNodeAll_32 : treeBlock 32 5 p2a5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bNodeAll_m1_0 : treeBlock 0 16 p2a5bCheck = true := @treeBlock_merge 0 8 8 p2a5bCheck p2a5bNodeAll_0 p2a5bNodeAll_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bNodeAll_m1_16 : treeBlock 16 16 p2a5bCheck = true := @treeBlock_merge 16 8 8 p2a5bCheck p2a5bNodeAll_16 p2a5bNodeAll_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bNodeAll_m2_0 : treeBlock 0 32 p2a5bCheck = true := @treeBlock_merge 0 16 16 p2a5bCheck p2a5bNodeAll_m1_0 p2a5bNodeAll_m1_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bNodeAll_m3_0 : treeBlock 0 37 p2a5bCheck = true := @treeBlock_merge 0 32 5 p2a5bCheck p2a5bNodeAll_m2_0 p2a5bNodeAll_32
theorem p2a5bNodeAll : treeBlock 0 37 p2a5bCheck = true := p2a5bNodeAll_m3_0
theorem p2a5bRoots : dagCheckRoots p2a5bMask p2a5bGoal none (dagKnownCloses p2a5bGoal p2a5bCuts) p2a5bWitnesses (dagRef 37 p2a5bStates p2a5bMoves p2a5bLinks 0) p2a5bStock 5 = true := p2a5bRootAll
theorem p2a5bKnown : Known p2a5bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5bLower : Lower p2a5bMask p2a5bStock p2a5bGoal 6 := by
  apply lowerDag _ _ _ _ p2a5bAutos _ _ _ p2a5bKnown _ p2a5bRoots p2a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p3a5bMask : Word := 0xff00ff00000000
abbrev p3a5bGoal : Word := targetWord &&& p3a5bMask
def p3a5bStock := projectDAGStock p3a5bMask sBase [0, 1, 2, 4]
def p3a5bFact : Bound := (p3a5bMask,p3a5bStock,5,p3a5bGoal)
def p3a5bWitnesses := unpackWitnesses p3a5bStock [17954, 280097, 543265, 811553]
def p3a5bCuts : List Bound := [p3a4a5bFact]
def p3a5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p3a5bData : Forest := fun _ => (0,0)
def p3a5bStates := dagTrace p3a5bMask p3a5bStock 4 p3a5bData
def p3a5bMoveCert : List (DagMoveRecord 256) := []
def p3a5bMoves := dagMoves p3a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a5bAutos : DagMovesOK p3a5bMask p3a5bGoal 256 p3a5bMoves := dagMovesOfCheck (by decide +kernel)
def p3a5bSample : DagSample := (0,0)
def p3a5bTags : Nat → List DagSignals := fun _ => []
def p3a5bCheck := dagCheckNode p3a5bMask p3a5bGoal none (dagKnownCloses p3a5bGoal p3a5bCuts) 0 p3a5bStates p3a5bMoves p3a5bLinks p3a5bSample p3a5bTags
def p3a5bRootAt (token : Nat) : Bool :=
  let s := rootState p3a5bStock 4 token
  !dagAllowedRoot p3a5bWitnesses s.2.1 || dagLocal p3a5bMask p3a5bGoal none (dagKnownCloses p3a5bGoal p3a5bCuts) s ||
  dagRef 0 p3a5bStates p3a5bMoves p3a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a5bRootAll_0 : treeBlock 0 16 p3a5bRootAt = true := by decide +kernel
theorem p3a5bRootAll : treeBlock 0 16 p3a5bRootAt = true := p3a5bRootAll_0
theorem p3a5bNodeAll : treeBlock 0 0 p3a5bCheck = true := rfl
theorem p3a5bRoots : dagCheckRoots p3a5bMask p3a5bGoal none (dagKnownCloses p3a5bGoal p3a5bCuts) p3a5bWitnesses (dagRef 0 p3a5bStates p3a5bMoves p3a5bLinks 0) p3a5bStock 4 = true := p3a5bRootAll
theorem p3a5bKnown : Known p3a5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3a4a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a5bLower : Lower p3a5bMask p3a5bStock p3a5bGoal 5 := by
  apply lowerDag _ _ _ _ p3a5bAutos _ _ _ p3a5bKnown _ p3a5bRoots p3a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p3a5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p4a5bMask : Word := 0xffff00000000
abbrev p4a5bGoal : Word := targetWord &&& p4a5bMask
def p4a5bStock := projectDAGStock p4a5bMask sBase [0, 1, 2, 3]
def p4a5bFact : Bound := (p4a5bMask,p4a5bStock,5,p4a5bGoal)
def p4a5bWitnesses := unpackWitnesses p4a5bStock [17954, 280097, 543265, 807457]
def p4a5bCuts : List Bound := [p3a4a5bFact]
def p4a5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p4a5bData : Forest := fun _ => (0,0)
def p4a5bStates := dagTrace p4a5bMask p4a5bStock 4 p4a5bData
def p4a5bMoveCert : List (DagMoveRecord 256) := []
def p4a5bMoves := dagMoves p4a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a5bAutos : DagMovesOK p4a5bMask p4a5bGoal 256 p4a5bMoves := dagMovesOfCheck (by decide +kernel)
def p4a5bSample : DagSample := (0,0)
def p4a5bTags : Nat → List DagSignals := fun _ => []
def p4a5bCheck := dagCheckNode p4a5bMask p4a5bGoal none (dagKnownCloses p4a5bGoal p4a5bCuts) 0 p4a5bStates p4a5bMoves p4a5bLinks p4a5bSample p4a5bTags
def p4a5bRootAt (token : Nat) : Bool :=
  let s := rootState p4a5bStock 4 token
  !dagAllowedRoot p4a5bWitnesses s.2.1 || dagLocal p4a5bMask p4a5bGoal none (dagKnownCloses p4a5bGoal p4a5bCuts) s ||
  dagRef 0 p4a5bStates p4a5bMoves p4a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a5bRootAll_0 : treeBlock 0 16 p4a5bRootAt = true := by decide +kernel
theorem p4a5bRootAll : treeBlock 0 16 p4a5bRootAt = true := p4a5bRootAll_0
theorem p4a5bNodeAll : treeBlock 0 0 p4a5bCheck = true := rfl
theorem p4a5bRoots : dagCheckRoots p4a5bMask p4a5bGoal none (dagKnownCloses p4a5bGoal p4a5bCuts) p4a5bWitnesses (dagRef 0 p4a5bStates p4a5bMoves p4a5bLinks 0) p4a5bStock 4 = true := p4a5bRootAll
theorem p4a5bKnown : Known p4a5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3a4a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a5bLower : Lower p4a5bMask p4a5bStock p4a5bGoal 5 := by
  apply lowerDag _ _ _ _ p4a5bAutos _ _ _ p4a5bKnown _ p4a5bRoots p4a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p4a5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p5bMask : Word := 0xffffffff00000000
abbrev p5bGoal : Word := targetWord &&& p5bMask
def p5bStock := projectDAGStock p5bMask sBase [0, 1, 2, 3, 4]
def p5bFact : Bound := (p5bMask,p5bStock,8,p5bGoal)
def p5bWitnesses := unpackWitnesses p5bStock [17954, 280097, 543265, 807457, 1073697]
def p5bCuts : List Bound := [p2a5bFact, p3a5bFact, p4a5bFact, p3a4a5bFact]
def p5bLinks : DagLinks := dagLookupLinks 0x310620c4188310620c4188310620c4188310620c4188310611c03803005d3ba168ed05a0b41682d05a0b23606b8d61aa3506a0540a8150289d10a2138e704c29632c2494818c50ce184308610c2184308610c2093f274ad558a2e3548990f414a20834c0e001 0x2431448634840811c0d230144504080069100a2181a423408587904102019a409307e080f80d1e8143c04074068d40a1d81a3902878022ec101c0143a01172080e00d1bb1ab66296a022b1880798a2b6201c628d3d112020b303d5006a7c045961c2203562062940a4f008b00425e06cb804968072cc385725834c5157a2243415267aa0cd53e1c223354c66294ca523212363d44c6c858c503101f3423c66c74034e98e9c0423608268100c81b180352e068580a4a8141400826084480d8880f1001a1f8703a4b0698a0cc381725828cdc4995883150e628180dc2815840130601e0802408040001f 11 4 12 7 0 5
def p5bData : Forest := fun i => decodeNode 6 18 0x18d37034d00a34040c80a32034af0f29040a24c26040840d2102884045b0406404580405c0d17635598a560115bd10b03d2f0e0a03128108903624048900e270e0892c23d10733d1ccd47c3818cc4632919908563d158d8563115880534214cd8531d101084041101004036100d44034100a440281002040420c0d8301e0c0683c380a4b023140b0e0192c04cdc132b04c541314040dc102b0404c100f0402410080407c0 i
def p5bStates := dagTrace p5bMask p5bStock 7 p5bData
def p5bMoveCert : List (DagMoveRecord 256) := []
def p5bMoves := dagMoves p5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bAutos : DagMovesOK p5bMask p5bGoal 256 p5bMoves := dagMovesOfCheck (by decide +kernel)
def p5bSample : DagSample := (0x1a09858261908c48251508c7826190c478251c0e84223150a46836150b8643a108c4542b108946835190d8582e108a4543a,22)
def p5bTags := dagTraceTags p5bMask 22 (dagTagBases p5bStock 0xa59900ad1f5463cecdd34ed8f2 0x29e5184da917544142a2d24010a2 22) 7 p5bData
def p5bCheck := dagCheckNode p5bMask p5bGoal none (dagKnownCloses p5bGoal p5bCuts) 73 p5bStates p5bMoves p5bLinks p5bSample p5bTags
def p5bRootAt (token : Nat) : Bool :=
  let s := rootState p5bStock 7 token
  !dagAllowedRoot p5bWitnesses s.2.1 || dagLocal p5bMask p5bGoal none (dagKnownCloses p5bGoal p5bCuts) s ||
  dagRef 73 p5bStates p5bMoves p5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bRootAll_0 : treeBlock 0 32 p5bRootAt = true := by decide +kernel
theorem p5bRootAll : treeBlock 0 32 p5bRootAt = true := p5bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_0 : treeBlock 0 8 p5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_8 : treeBlock 8 8 p5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_16 : treeBlock 16 8 p5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_24 : treeBlock 24 8 p5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_32 : treeBlock 32 8 p5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_40 : treeBlock 40 8 p5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_48 : treeBlock 48 8 p5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_56 : treeBlock 56 8 p5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_64 : treeBlock 64 8 p5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_72 : treeBlock 72 1 p5bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_m1_0 : treeBlock 0 16 p5bCheck = true := @treeBlock_merge 0 8 8 p5bCheck p5bNodeAll_0 p5bNodeAll_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_m1_16 : treeBlock 16 16 p5bCheck = true := @treeBlock_merge 16 8 8 p5bCheck p5bNodeAll_16 p5bNodeAll_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_m1_32 : treeBlock 32 16 p5bCheck = true := @treeBlock_merge 32 8 8 p5bCheck p5bNodeAll_32 p5bNodeAll_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_m1_48 : treeBlock 48 16 p5bCheck = true := @treeBlock_merge 48 8 8 p5bCheck p5bNodeAll_48 p5bNodeAll_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_m1_64 : treeBlock 64 9 p5bCheck = true := @treeBlock_merge 64 8 1 p5bCheck p5bNodeAll_64 p5bNodeAll_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_m2_0 : treeBlock 0 32 p5bCheck = true := @treeBlock_merge 0 16 16 p5bCheck p5bNodeAll_m1_0 p5bNodeAll_m1_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_m2_32 : treeBlock 32 32 p5bCheck = true := @treeBlock_merge 32 16 16 p5bCheck p5bNodeAll_m1_32 p5bNodeAll_m1_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_m3_0 : treeBlock 0 64 p5bCheck = true := @treeBlock_merge 0 32 32 p5bCheck p5bNodeAll_m2_0 p5bNodeAll_m2_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bNodeAll_m4_0 : treeBlock 0 73 p5bCheck = true := @treeBlock_merge 0 64 9 p5bCheck p5bNodeAll_m3_0 p5bNodeAll_m1_64
theorem p5bNodeAll : treeBlock 0 73 p5bCheck = true := p5bNodeAll_m4_0
theorem p5bRoots : dagCheckRoots p5bMask p5bGoal none (dagKnownCloses p5bGoal p5bCuts) p5bWitnesses (dagRef 73 p5bStates p5bMoves p5bLinks 0) p5bStock 7 = true := p5bRootAll
theorem p5bKnown : Known p5bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3a4a5bLower) p4a5bLower) p3a5bLower) p2a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bLower : Lower p5bMask p5bStock p5bGoal 8 := by
  apply lowerDag _ _ _ _ p5bAutos _ _ _ p5bKnown _ p5bRoots p5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p4aMask : Word := 0xffff0000ffff
abbrev p4aGoal : Word := targetWord &&& p4aMask
def p4aStock := projectDAGStock p4aMask sBase [0, 1, 2, 3, 5]
def p4aFact : Bound := (p4aMask,p4aStock,8,p4aGoal)
def p4aWitnesses := unpackWitnesses p4aStock [3590, 265733, 527875, 791041, 1066499]
def p4aCuts : List Bound := [p3a4aFact]
def p4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p4aData : Forest := fun _ => (0,0)
def p4aStates := dagTrace p4aMask p4aStock 7 p4aData
def p4aMoveCert : List (DagMoveRecord 256) := []
def p4aMoves := dagMoves p4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4aAutos : DagMovesOK p4aMask p4aGoal 256 p4aMoves := dagMovesOfCheck (by decide +kernel)
def p4aSample : DagSample := (0,0)
def p4aTags : Nat → List DagSignals := fun _ => []
def p4aCheck := dagCheckNode p4aMask p4aGoal none (dagKnownCloses p4aGoal p4aCuts) 0 p4aStates p4aMoves p4aLinks p4aSample p4aTags
def p4aRootAt (token : Nat) : Bool :=
  let s := rootState p4aStock 7 token
  !dagAllowedRoot p4aWitnesses s.2.1 || dagLocal p4aMask p4aGoal none (dagKnownCloses p4aGoal p4aCuts) s ||
  dagRef 0 p4aStates p4aMoves p4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4aRootAll_0 : treeBlock 0 32 p4aRootAt = true := by decide +kernel
theorem p4aRootAll : treeBlock 0 32 p4aRootAt = true := p4aRootAll_0
theorem p4aNodeAll : treeBlock 0 0 p4aCheck = true := rfl
theorem p4aRoots : dagCheckRoots p4aMask p4aGoal none (dagKnownCloses p4aGoal p4aCuts) p4aWitnesses (dagRef 0 p4aStates p4aMoves p4aLinks 0) p4aStock 7 = true := p4aRootAll
theorem p4aKnown : Known p4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4aLower : Lower p4aMask p4aStock p4aGoal 8 := by
  apply lowerDag _ _ _ _ p4aAutos _ _ _ p4aKnown _ p4aRoots p4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b2a5aMask : Word := 0xc0c0c0c
abbrev p1b2a5aGoal : Word := targetWord &&& p1b2a5aMask
def p1b2a5aStock := projectDAGStock p1b2a5aMask sBase [0, 3, 4]
def p1b2a5aFact : Bound := (p1b2a5aMask,p1b2a5aStock,4,p1b2a5aGoal)
def p1b2a5aWitnesses := unpackWitnesses p1b2a5aStock [5642, 267779, 534019]
def p1b2a5aCuts : List Bound := []
def p1b2a5aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p1b2a5aData : Forest := fun i => decodeNode 1 4 0xe i
def p1b2a5aStates := dagTrace p1b2a5aMask p1b2a5aStock 3 p1b2a5aData
def p1b2a5aMoveCert : List (DagMoveRecord 256) := []
def p1b2a5aMoves := dagMoves p1b2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2a5aAutos : DagMovesOK p1b2a5aMask p1b2a5aGoal 256 p1b2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p1b2a5aSample : DagSample := (0x906806130502c141a0904c060b,6)
def p1b2a5aTags := dagTraceTags p1b2a5aMask 6 (dagTagBases p1b2a5aStock 0x36b5b 0x22311 6) 3 p1b2a5aData
def p1b2a5aCheck := dagCheckNode p1b2a5aMask p1b2a5aGoal none (dagKnownCloses p1b2a5aGoal p1b2a5aCuts) 1 p1b2a5aStates p1b2a5aMoves p1b2a5aLinks p1b2a5aSample p1b2a5aTags
def p1b2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p1b2a5aStock 3 token
  !dagAllowedRoot p1b2a5aWitnesses s.2.1 || dagLocal p1b2a5aMask p1b2a5aGoal none (dagKnownCloses p1b2a5aGoal p1b2a5aCuts) s ||
  dagRef 1 p1b2a5aStates p1b2a5aMoves p1b2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2a5aRootAll_0 : treeBlock 0 8 p1b2a5aRootAt = true := by decide +kernel
theorem p1b2a5aRootAll : treeBlock 0 8 p1b2a5aRootAt = true := p1b2a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2a5aNodeAll_0 : treeBlock 0 1 p1b2a5aCheck = true := by decide +kernel
theorem p1b2a5aNodeAll : treeBlock 0 1 p1b2a5aCheck = true := p1b2a5aNodeAll_0
theorem p1b2a5aRoots : dagCheckRoots p1b2a5aMask p1b2a5aGoal none (dagKnownCloses p1b2a5aGoal p1b2a5aCuts) p1b2a5aWitnesses (dagRef 1 p1b2a5aStates p1b2a5aMoves p1b2a5aLinks 0) p1b2a5aStock 3 = true := p1b2a5aRootAll
theorem p1b2a5aKnown : Known p1b2a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2a5aLower : Lower p1b2a5aMask p1b2a5aStock p1b2a5aGoal 4 := by
  apply lowerDag _ _ _ _ p1b2a5aAutos _ _ _ p1b2a5aKnown _ p1b2a5aRoots p1b2a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1b2aMask : Word := 0xc0c0c0c0c0c0c0c
abbrev p1b2aGoal : Word := targetWord &&& p1b2aMask
def p1b2aStock := projectDAGStock p1b2aMask sBase [0, 3, 4, 5]
def p1b2aFact : Bound := (p1b2aMask,p1b2aStock,5,p1b2aGoal)
def p1b2aWitnesses := unpackWitnesses p1b2aStock [5642, 267779, 534019, 804355]
def p1b2aCuts : List Bound := [p1b2a5aFact]
def p1b2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b2aData : Forest := fun _ => (0,0)
def p1b2aStates := dagTrace p1b2aMask p1b2aStock 4 p1b2aData
def p1b2aMoveCert : List (DagMoveRecord 256) := []
def p1b2aMoves := dagMoves p1b2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2aAutos : DagMovesOK p1b2aMask p1b2aGoal 256 p1b2aMoves := dagMovesOfCheck (by decide +kernel)
def p1b2aSample : DagSample := (0,0)
def p1b2aTags : Nat → List DagSignals := fun _ => []
def p1b2aCheck := dagCheckNode p1b2aMask p1b2aGoal none (dagKnownCloses p1b2aGoal p1b2aCuts) 0 p1b2aStates p1b2aMoves p1b2aLinks p1b2aSample p1b2aTags
def p1b2aRootAt (token : Nat) : Bool :=
  let s := rootState p1b2aStock 4 token
  !dagAllowedRoot p1b2aWitnesses s.2.1 || dagLocal p1b2aMask p1b2aGoal none (dagKnownCloses p1b2aGoal p1b2aCuts) s ||
  dagRef 0 p1b2aStates p1b2aMoves p1b2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2aRootAll_0 : treeBlock 0 16 p1b2aRootAt = true := by decide +kernel
theorem p1b2aRootAll : treeBlock 0 16 p1b2aRootAt = true := p1b2aRootAll_0
theorem p1b2aNodeAll : treeBlock 0 0 p1b2aCheck = true := rfl
theorem p1b2aRoots : dagCheckRoots p1b2aMask p1b2aGoal none (dagKnownCloses p1b2aGoal p1b2aCuts) p1b2aWitnesses (dagRef 0 p1b2aStates p1b2aMoves p1b2aLinks 0) p1b2aStock 4 = true := p1b2aRootAll
theorem p1b2aKnown : Known p1b2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2aLower : Lower p1b2aMask p1b2aStock p1b2aGoal 5 := by
  apply lowerDag _ _ _ _ p1b2aAutos _ _ _ p1b2aKnown _ p1b2aRoots p1b2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b3aMask : Word := 0xcc00cc00cc00cc
abbrev p1b3aGoal : Word := targetWord &&& p1b3aMask
def p1b3aStock := projectDAGStock p1b3aMask sBase [0, 2, 4, 5]
def p1b3aFact : Bound := (p1b3aMask,p1b3aStock,5,p1b3aGoal)
def p1b3aWitnesses := unpackWitnesses p1b3aStock [3590, 265731, 534019, 804355]
def p1b3aCuts : List Bound := [p1b3a4aFact]
def p1b3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b3aData : Forest := fun _ => (0,0)
def p1b3aStates := dagTrace p1b3aMask p1b3aStock 4 p1b3aData
def p1b3aMoveCert : List (DagMoveRecord 256) := []
def p1b3aMoves := dagMoves p1b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3aAutos : DagMovesOK p1b3aMask p1b3aGoal 256 p1b3aMoves := dagMovesOfCheck (by decide +kernel)
def p1b3aSample : DagSample := (0,0)
def p1b3aTags : Nat → List DagSignals := fun _ => []
def p1b3aCheck := dagCheckNode p1b3aMask p1b3aGoal none (dagKnownCloses p1b3aGoal p1b3aCuts) 0 p1b3aStates p1b3aMoves p1b3aLinks p1b3aSample p1b3aTags
def p1b3aRootAt (token : Nat) : Bool :=
  let s := rootState p1b3aStock 4 token
  !dagAllowedRoot p1b3aWitnesses s.2.1 || dagLocal p1b3aMask p1b3aGoal none (dagKnownCloses p1b3aGoal p1b3aCuts) s ||
  dagRef 0 p1b3aStates p1b3aMoves p1b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3aRootAll_0 : treeBlock 0 16 p1b3aRootAt = true := by decide +kernel
theorem p1b3aRootAll : treeBlock 0 16 p1b3aRootAt = true := p1b3aRootAll_0
theorem p1b3aNodeAll : treeBlock 0 0 p1b3aCheck = true := rfl
theorem p1b3aRoots : dagCheckRoots p1b3aMask p1b3aGoal none (dagKnownCloses p1b3aGoal p1b3aCuts) p1b3aWitnesses (dagRef 0 p1b3aStates p1b3aMoves p1b3aLinks 0) p1b3aStock 4 = true := p1b3aRootAll
theorem p1b3aKnown : Known p1b3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3aLower : Lower p1b3aMask p1b3aStock p1b3aGoal 5 := by
  apply lowerDag _ _ _ _ p1b3aAutos _ _ _ p1b3aKnown _ p1b3aRoots p1b3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b4aMask : Word := 0xcccc0000cccc
abbrev p1b4aGoal : Word := targetWord &&& p1b4aMask
def p1b4aStock := projectDAGStock p1b4aMask sBase [0, 2, 3, 5]
def p1b4aFact : Bound := (p1b4aMask,p1b4aStock,5,p1b4aGoal)
def p1b4aWitnesses := unpackWitnesses p1b4aStock [3590, 265731, 529923, 804355]
def p1b4aCuts : List Bound := [p1b3a4aFact]
def p1b4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b4aData : Forest := fun _ => (0,0)
def p1b4aStates := dagTrace p1b4aMask p1b4aStock 4 p1b4aData
def p1b4aMoveCert : List (DagMoveRecord 256) := []
def p1b4aMoves := dagMoves p1b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4aAutos : DagMovesOK p1b4aMask p1b4aGoal 256 p1b4aMoves := dagMovesOfCheck (by decide +kernel)
def p1b4aSample : DagSample := (0,0)
def p1b4aTags : Nat → List DagSignals := fun _ => []
def p1b4aCheck := dagCheckNode p1b4aMask p1b4aGoal none (dagKnownCloses p1b4aGoal p1b4aCuts) 0 p1b4aStates p1b4aMoves p1b4aLinks p1b4aSample p1b4aTags
def p1b4aRootAt (token : Nat) : Bool :=
  let s := rootState p1b4aStock 4 token
  !dagAllowedRoot p1b4aWitnesses s.2.1 || dagLocal p1b4aMask p1b4aGoal none (dagKnownCloses p1b4aGoal p1b4aCuts) s ||
  dagRef 0 p1b4aStates p1b4aMoves p1b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4aRootAll_0 : treeBlock 0 16 p1b4aRootAt = true := by decide +kernel
theorem p1b4aRootAll : treeBlock 0 16 p1b4aRootAt = true := p1b4aRootAll_0
theorem p1b4aNodeAll : treeBlock 0 0 p1b4aCheck = true := rfl
theorem p1b4aRoots : dagCheckRoots p1b4aMask p1b4aGoal none (dagKnownCloses p1b4aGoal p1b4aCuts) p1b4aWitnesses (dagRef 0 p1b4aStates p1b4aMoves p1b4aLinks 0) p1b4aStock 4 = true := p1b4aRootAll
theorem p1b4aKnown : Known p1b4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4aLower : Lower p1b4aMask p1b4aStock p1b4aGoal 5 := by
  apply lowerDag _ _ _ _ p1b4aAutos _ _ _ p1b4aKnown _ p1b4aRoots p1b4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b5aMask : Word := 0xcccccccc
abbrev p1b5aGoal : Word := targetWord &&& p1b5aMask
def p1b5aStock := projectDAGStock p1b5aMask sBase [0, 2, 3, 4]
def p1b5aFact : Bound := (p1b5aMask,p1b5aStock,5,p1b5aGoal)
def p1b5aWitnesses := unpackWitnesses p1b5aStock [3590, 265731, 529923, 796163]
def p1b5aCuts : List Bound := [p1b2a5aFact]
def p1b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b5aData : Forest := fun _ => (0,0)
def p1b5aStates := dagTrace p1b5aMask p1b5aStock 4 p1b5aData
def p1b5aMoveCert : List (DagMoveRecord 256) := []
def p1b5aMoves := dagMoves p1b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b5aAutos : DagMovesOK p1b5aMask p1b5aGoal 256 p1b5aMoves := dagMovesOfCheck (by decide +kernel)
def p1b5aSample : DagSample := (0,0)
def p1b5aTags : Nat → List DagSignals := fun _ => []
def p1b5aCheck := dagCheckNode p1b5aMask p1b5aGoal none (dagKnownCloses p1b5aGoal p1b5aCuts) 0 p1b5aStates p1b5aMoves p1b5aLinks p1b5aSample p1b5aTags
def p1b5aRootAt (token : Nat) : Bool :=
  let s := rootState p1b5aStock 4 token
  !dagAllowedRoot p1b5aWitnesses s.2.1 || dagLocal p1b5aMask p1b5aGoal none (dagKnownCloses p1b5aGoal p1b5aCuts) s ||
  dagRef 0 p1b5aStates p1b5aMoves p1b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b5aRootAll_0 : treeBlock 0 16 p1b5aRootAt = true := by decide +kernel
theorem p1b5aRootAll : treeBlock 0 16 p1b5aRootAt = true := p1b5aRootAll_0
theorem p1b5aNodeAll : treeBlock 0 0 p1b5aCheck = true := rfl
theorem p1b5aRoots : dagCheckRoots p1b5aMask p1b5aGoal none (dagKnownCloses p1b5aGoal p1b5aCuts) p1b5aWitnesses (dagRef 0 p1b5aStates p1b5aMoves p1b5aLinks 0) p1b5aStock 4 = true := p1b5aRootAll
theorem p1b5aKnown : Known p1b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b5aLower : Lower p1b5aMask p1b5aStock p1b5aGoal 5 := by
  apply lowerDag _ _ _ _ p1b5aAutos _ _ _ p1b5aKnown _ p1b5aRoots p1b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1bMask : Word := 0x4444444444444444
abbrev p0a1bGoal : Word := targetWord &&& p0a1bMask
def p0a1bStock := projectDAGStock p0a1bMask sBase [2, 3, 4, 5]
def p0a1bFact : Bound := (p0a1bMask,p0a1bStock,4,p0a1bGoal)
def p0a1bWitnesses := unpackWitnesses p0a1bStock [7178, 269318, 537610, 805894]
def p0a1bCuts : List Bound := []
def p0a1bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a1bData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a1bStates := dagTrace p0a1bMask p0a1bStock 3 p0a1bData
def p0a1bMoveCert : List (DagMoveRecord 256) := []
def p0a1bMoves := dagMoves p0a1bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1bAutos : DagMovesOK p0a1bMask p0a1bGoal 256 p0a1bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1bSample : DagSample := (0x641a05038541a190982c0e,5)
def p0a1bTags := dagTraceTags p0a1bMask 5 (dagTagBases p0a1bStock 0x153ab 0xb4d81 5) 3 p0a1bData
def p0a1bCheck := dagCheckNode p0a1bMask p0a1bGoal none (dagKnownCloses p0a1bGoal p0a1bCuts) 1 p0a1bStates p0a1bMoves p0a1bLinks p0a1bSample p0a1bTags
def p0a1bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1bStock 3 token
  !dagAllowedRoot p0a1bWitnesses s.2.1 || dagLocal p0a1bMask p0a1bGoal none (dagKnownCloses p0a1bGoal p0a1bCuts) s ||
  dagRef 1 p0a1bStates p0a1bMoves p0a1bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1bRootAll_0 : treeBlock 0 16 p0a1bRootAt = true := by decide +kernel
theorem p0a1bRootAll : treeBlock 0 16 p0a1bRootAt = true := p0a1bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1bNodeAll_0 : treeBlock 0 1 p0a1bCheck = true := by decide +kernel
theorem p0a1bNodeAll : treeBlock 0 1 p0a1bCheck = true := p0a1bNodeAll_0
theorem p0a1bRoots : dagCheckRoots p0a1bMask p0a1bGoal none (dagKnownCloses p0a1bGoal p0a1bCuts) p0a1bWitnesses (dagRef 1 p0a1bStates p0a1bMoves p0a1bLinks 0) p0a1bStock 3 = true := p0a1bRootAll
theorem p0a1bKnown : Known p0a1bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1bLower : Lower p0a1bMask p0a1bStock p0a1bGoal 4 := by
  apply lowerDag _ _ _ _ p0a1bAutos _ _ _ p0a1bKnown _ p0a1bRoots p0a1bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1bMask : Word := 0xcccccccccccccccc
abbrev p1bGoal : Word := targetWord &&& p1bMask
def p1bStock := projectDAGStock p1bMask sBase [0, 2, 3, 4, 5]
def p1bFact : Bound := (p1bMask,p1bStock,7,p1bGoal)
def p1bWitnesses := unpackWitnesses p1bStock [3590, 265731, 529923, 796163, 1066499]
def p1bCuts : List Bound := [p1b2aFact, p1b3aFact, p1b4aFact, p1b5aFact, p0a1bFact]
def p1bLinks : DagLinks := dagLookupLinks 0x119 0x141f 3 1 5 2 0 2
def p1bData : Forest := fun i => decodeNode 1 6 0x47e i
def p1bStates := dagTrace p1bMask p1bStock 6 p1bData
def p1bMoveCert : List (DagMoveRecord 256) := []
def p1bMoves := dagMoves p1bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1bAutos : DagMovesOK p1bMask p1bGoal 256 p1bMoves := dagMovesOfCheck (by decide +kernel)
def p1bSample : DagSample := (0x150e8241305038060b0188c0613190e86436150ac2c36050680c0e0181c0c07,14)
def p1bTags := dagTraceTags p1bMask 14 (dagTagBases p1bStock 0x22f0c762cac215d723 0x20e043428280054702 14) 6 p1bData
def p1bCheck := dagCheckNode p1bMask p1bGoal none (dagKnownCloses p1bGoal p1bCuts) 2 p1bStates p1bMoves p1bLinks p1bSample p1bTags
def p1bRootAt (token : Nat) : Bool :=
  let s := rootState p1bStock 6 token
  !dagAllowedRoot p1bWitnesses s.2.1 || dagLocal p1bMask p1bGoal none (dagKnownCloses p1bGoal p1bCuts) s ||
  dagRef 2 p1bStates p1bMoves p1bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1bRootAll_0 : treeBlock 0 32 p1bRootAt = true := by decide +kernel
theorem p1bRootAll : treeBlock 0 32 p1bRootAt = true := p1bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1bNodeAll_0 : treeBlock 0 2 p1bCheck = true := by decide +kernel
theorem p1bNodeAll : treeBlock 0 2 p1bCheck = true := p1bNodeAll_0
theorem p1bRoots : dagCheckRoots p1bMask p1bGoal none (dagKnownCloses p1bGoal p1bCuts) p1bWitnesses (dagRef 2 p1bStates p1bMoves p1bLinks 0) p1bStock 6 = true := p1bRootAll
theorem p1bKnown : Known p1bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1bLower) p1b5aLower) p1b4aLower) p1b3aLower) p1b2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1bLower : Lower p1bMask p1bStock p1bGoal 7 := by
  apply lowerDag _ _ _ _ p1bAutos _ _ _ p1bKnown _ p1bRoots p1bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p2aMask : Word := 0xf0f0f0f0f0f0f0f
abbrev p2aGoal : Word := targetWord &&& p2aMask
def p2aStock := projectDAGStock p2aMask sBase [0, 1, 3, 4, 5]
def p2aFact : Bound := (p2aMask,p2aStock,7,p2aGoal)
def p2aWitnesses := unpackWitnesses p2aStock [4616, 275480, 528897, 795137, 1066499]
def p2aCuts : List Bound := [p2a5bFact]
def p2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2aData : Forest := fun _ => (0,0)
def p2aStates := dagTrace p2aMask p2aStock 6 p2aData
def p2aMoveCert : List (DagMoveRecord 256) := []
def p2aMoves := dagMoves p2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2aAutos : DagMovesOK p2aMask p2aGoal 256 p2aMoves := dagMovesOfCheck (by decide +kernel)
def p2aSample : DagSample := (0,0)
def p2aTags : Nat → List DagSignals := fun _ => []
def p2aCheck := dagCheckNode p2aMask p2aGoal none (dagKnownCloses p2aGoal p2aCuts) 0 p2aStates p2aMoves p2aLinks p2aSample p2aTags
def p2aRootAt (token : Nat) : Bool :=
  let s := rootState p2aStock 6 token
  !dagAllowedRoot p2aWitnesses s.2.1 || dagLocal p2aMask p2aGoal none (dagKnownCloses p2aGoal p2aCuts) s ||
  dagRef 0 p2aStates p2aMoves p2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2aRootAll_0 : treeBlock 0 32 p2aRootAt = true := by decide +kernel
theorem p2aRootAll : treeBlock 0 32 p2aRootAt = true := p2aRootAll_0
theorem p2aNodeAll : treeBlock 0 0 p2aCheck = true := rfl
theorem p2aRoots : dagCheckRoots p2aMask p2aGoal none (dagKnownCloses p2aGoal p2aCuts) p2aWitnesses (dagRef 0 p2aStates p2aMoves p2aLinks 0) p2aStock 6 = true := p2aRootAll
theorem p2aKnown : Known p2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p2a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2aLower : Lower p2aMask p2aStock p2aGoal 7 := by
  apply lowerDag _ _ _ _ p2aAutos _ _ _ p2aKnown _ p2aRoots p2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2a5aMask : Word := 0xf0f0f0f
abbrev p2a5aGoal : Word := targetWord &&& p2a5aMask
def p2a5aStock := projectDAGStock p2a5aMask sBase [0, 1, 3, 4]
def p2a5aFact : Bound := (p2a5aMask,p2a5aStock,5,p2a5aGoal)
def p2a5aWitnesses := unpackWitnesses p2a5aStock [4616, 275480, 528897, 795137]
def p2a5aCuts : List Bound := [p1b2a5aFact]
def p2a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2a5aData : Forest := fun _ => (0,0)
def p2a5aStates := dagTrace p2a5aMask p2a5aStock 4 p2a5aData
def p2a5aMoveCert : List (DagMoveRecord 256) := []
def p2a5aMoves := dagMoves p2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5aAutos : DagMovesOK p2a5aMask p2a5aGoal 256 p2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p2a5aSample : DagSample := (0,0)
def p2a5aTags : Nat → List DagSignals := fun _ => []
def p2a5aCheck := dagCheckNode p2a5aMask p2a5aGoal none (dagKnownCloses p2a5aGoal p2a5aCuts) 0 p2a5aStates p2a5aMoves p2a5aLinks p2a5aSample p2a5aTags
def p2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p2a5aStock 4 token
  !dagAllowedRoot p2a5aWitnesses s.2.1 || dagLocal p2a5aMask p2a5aGoal none (dagKnownCloses p2a5aGoal p2a5aCuts) s ||
  dagRef 0 p2a5aStates p2a5aMoves p2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5aRootAll_0 : treeBlock 0 16 p2a5aRootAt = true := by decide +kernel
theorem p2a5aRootAll : treeBlock 0 16 p2a5aRootAt = true := p2a5aRootAll_0
theorem p2a5aNodeAll : treeBlock 0 0 p2a5aCheck = true := rfl
theorem p2a5aRoots : dagCheckRoots p2a5aMask p2a5aGoal none (dagKnownCloses p2a5aGoal p2a5aCuts) p2a5aWitnesses (dagRef 0 p2a5aStates p2a5aMoves p2a5aLinks 0) p2a5aStock 4 = true := p2a5aRootAll
theorem p2a5aKnown : Known p2a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a5aLower : Lower p2a5aMask p2a5aStock p2a5aGoal 5 := by
  apply lowerDag _ _ _ _ p2a5aAutos _ _ _ p2a5aKnown _ p2a5aRoots p2a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b4a5aMask : Word := 0xcccc
abbrev p1b4a5aGoal : Word := targetWord &&& p1b4a5aMask
def p1b4a5aStock := projectDAGStock p1b4a5aMask sBase [0, 2, 3]
def p1b4a5aFact : Bound := (p1b4a5aMask,p1b4a5aStock,4,p1b4a5aGoal)
def p1b4a5aWitnesses := unpackWitnesses p1b4a5aStock [3590, 265731, 529923]
def p1b4a5aCuts : List Bound := []
def p1b4a5aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p1b4a5aData : Forest := fun i => decodeNode 1 4 0xe i
def p1b4a5aStates := dagTrace p1b4a5aMask p1b4a5aStock 3 p1b4a5aData
def p1b4a5aMoveCert : List (DagMoveRecord 256) := []
def p1b4a5aMoves := dagMoves p1b4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4a5aAutos : DagMovesOK p1b4a5aMask p1b4a5aGoal 256 p1b4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p1b4a5aSample : DagSample := (0x5038060b0301c0c0e0502c0607,6)
def p1b4a5aTags := dagTraceTags p1b4a5aMask 6 (dagTagBases p1b4a5aStock 0x36b5b 0x22311 6) 3 p1b4a5aData
def p1b4a5aCheck := dagCheckNode p1b4a5aMask p1b4a5aGoal none (dagKnownCloses p1b4a5aGoal p1b4a5aCuts) 1 p1b4a5aStates p1b4a5aMoves p1b4a5aLinks p1b4a5aSample p1b4a5aTags
def p1b4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p1b4a5aStock 3 token
  !dagAllowedRoot p1b4a5aWitnesses s.2.1 || dagLocal p1b4a5aMask p1b4a5aGoal none (dagKnownCloses p1b4a5aGoal p1b4a5aCuts) s ||
  dagRef 1 p1b4a5aStates p1b4a5aMoves p1b4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4a5aRootAll_0 : treeBlock 0 8 p1b4a5aRootAt = true := by decide +kernel
theorem p1b4a5aRootAll : treeBlock 0 8 p1b4a5aRootAt = true := p1b4a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4a5aNodeAll_0 : treeBlock 0 1 p1b4a5aCheck = true := by decide +kernel
theorem p1b4a5aNodeAll : treeBlock 0 1 p1b4a5aCheck = true := p1b4a5aNodeAll_0
theorem p1b4a5aRoots : dagCheckRoots p1b4a5aMask p1b4a5aGoal none (dagKnownCloses p1b4a5aGoal p1b4a5aCuts) p1b4a5aWitnesses (dagRef 1 p1b4a5aStates p1b4a5aMoves p1b4a5aLinks 0) p1b4a5aStock 3 = true := p1b4a5aRootAll
theorem p1b4a5aKnown : Known p1b4a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4a5aLower : Lower p1b4a5aMask p1b4a5aStock p1b4a5aGoal 4 := by
  apply lowerDag _ _ _ _ p1b4a5aAutos _ _ _ p1b4a5aKnown _ p1b4a5aRoots p1b4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p4a5aMask : Word := 0xffff
abbrev p4a5aGoal : Word := targetWord &&& p4a5aMask
def p4a5aStock := projectDAGStock p4a5aMask sBase [0, 1, 2, 3]
def p4a5aFact : Bound := (p4a5aMask,p4a5aStock,5,p4a5aGoal)
def p4a5aWitnesses := unpackWitnesses p4a5aStock [3590, 265733, 527875, 791041]
def p4a5aCuts : List Bound := [p1b4a5aFact]
def p4a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p4a5aData : Forest := fun _ => (0,0)
def p4a5aStates := dagTrace p4a5aMask p4a5aStock 4 p4a5aData
def p4a5aMoveCert : List (DagMoveRecord 256) := []
def p4a5aMoves := dagMoves p4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a5aAutos : DagMovesOK p4a5aMask p4a5aGoal 256 p4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p4a5aSample : DagSample := (0,0)
def p4a5aTags : Nat → List DagSignals := fun _ => []
def p4a5aCheck := dagCheckNode p4a5aMask p4a5aGoal none (dagKnownCloses p4a5aGoal p4a5aCuts) 0 p4a5aStates p4a5aMoves p4a5aLinks p4a5aSample p4a5aTags
def p4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p4a5aStock 4 token
  !dagAllowedRoot p4a5aWitnesses s.2.1 || dagLocal p4a5aMask p4a5aGoal none (dagKnownCloses p4a5aGoal p4a5aCuts) s ||
  dagRef 0 p4a5aStates p4a5aMoves p4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a5aRootAll_0 : treeBlock 0 16 p4a5aRootAt = true := by decide +kernel
theorem p4a5aRootAll : treeBlock 0 16 p4a5aRootAt = true := p4a5aRootAll_0
theorem p4a5aNodeAll : treeBlock 0 0 p4a5aCheck = true := rfl
theorem p4a5aRoots : dagCheckRoots p4a5aMask p4a5aGoal none (dagKnownCloses p4a5aGoal p4a5aCuts) p4a5aWitnesses (dagRef 0 p4a5aStates p4a5aMoves p4a5aLinks 0) p4a5aStock 4 = true := p4a5aRootAll
theorem p4a5aKnown : Known p4a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b4a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a5aLower : Lower p4a5aMask p4a5aStock p4a5aGoal 5 := by
  apply lowerDag _ _ _ _ p4a5aAutos _ _ _ p4a5aKnown _ p4a5aRoots p4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p4a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b4a5aMask : Word := 0xf0f0
abbrev p2b4a5aGoal : Word := targetWord &&& p2b4a5aMask
def p2b4a5aStock := projectDAGStock p2b4a5aMask sBase [0, 1, 3]
def p2b4a5aFact : Bound := (p2b4a5aMask,p2b4a5aStock,4,p2b4a5aGoal)
def p2b4a5aWitnesses := unpackWitnesses p2b4a5aStock [3590, 265733, 530949]
def p2b4a5aCuts : List Bound := []
def p2b4a5aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p2b4a5aData : Forest := fun i => decodeNode 1 4 0xe i
def p2b4a5aStates := dagTrace p2b4a5aMask p2b4a5aStock 3 p2b4a5aData
def p2b4a5aMoveCert : List (DagMoveRecord 256) := []
def p2b4a5aMoves := dagMoves p2b4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4a5aAutos : DagMovesOK p2b4a5aMask p2b4a5aGoal 256 p2b4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p2b4a5aSample : DagSample := (0x60380a0d0301c0c0e060340a07,6)
def p2b4a5aTags := dagTraceTags p2b4a5aMask 6 (dagTagBases p2b4a5aStock 0x36b5b 0x22311 6) 3 p2b4a5aData
def p2b4a5aCheck := dagCheckNode p2b4a5aMask p2b4a5aGoal none (dagKnownCloses p2b4a5aGoal p2b4a5aCuts) 1 p2b4a5aStates p2b4a5aMoves p2b4a5aLinks p2b4a5aSample p2b4a5aTags
def p2b4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p2b4a5aStock 3 token
  !dagAllowedRoot p2b4a5aWitnesses s.2.1 || dagLocal p2b4a5aMask p2b4a5aGoal none (dagKnownCloses p2b4a5aGoal p2b4a5aCuts) s ||
  dagRef 1 p2b4a5aStates p2b4a5aMoves p2b4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4a5aRootAll_0 : treeBlock 0 8 p2b4a5aRootAt = true := by decide +kernel
theorem p2b4a5aRootAll : treeBlock 0 8 p2b4a5aRootAt = true := p2b4a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4a5aNodeAll_0 : treeBlock 0 1 p2b4a5aCheck = true := by decide +kernel
theorem p2b4a5aNodeAll : treeBlock 0 1 p2b4a5aCheck = true := p2b4a5aNodeAll_0
theorem p2b4a5aRoots : dagCheckRoots p2b4a5aMask p2b4a5aGoal none (dagKnownCloses p2b4a5aGoal p2b4a5aCuts) p2b4a5aWitnesses (dagRef 1 p2b4a5aStates p2b4a5aMoves p2b4a5aLinks 0) p2b4a5aStock 3 = true := p2b4a5aRootAll
theorem p2b4a5aKnown : Known p2b4a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4a5aLower : Lower p2b4a5aMask p2b4a5aStock p2b4a5aGoal 4 := by
  apply lowerDag _ _ _ _ p2b4a5aAutos _ _ _ p2b4a5aKnown _ p2b4a5aRoots p2b4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p2b5aMask : Word := 0xf0f0f0f0
abbrev p2b5aGoal : Word := targetWord &&& p2b5aMask
def p2b5aStock := projectDAGStock p2b5aMask sBase [0, 1, 3, 4]
def p2b5aFact : Bound := (p2b5aMask,p2b5aStock,5,p2b5aGoal)
def p2b5aWitnesses := unpackWitnesses p2b5aStock [3590, 265733, 530949, 797189]
def p2b5aCuts : List Bound := [p2b4a5aFact]
def p2b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b5aData : Forest := fun _ => (0,0)
def p2b5aStates := dagTrace p2b5aMask p2b5aStock 4 p2b5aData
def p2b5aMoveCert : List (DagMoveRecord 256) := []
def p2b5aMoves := dagMoves p2b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5aAutos : DagMovesOK p2b5aMask p2b5aGoal 256 p2b5aMoves := dagMovesOfCheck (by decide +kernel)
def p2b5aSample : DagSample := (0,0)
def p2b5aTags : Nat → List DagSignals := fun _ => []
def p2b5aCheck := dagCheckNode p2b5aMask p2b5aGoal none (dagKnownCloses p2b5aGoal p2b5aCuts) 0 p2b5aStates p2b5aMoves p2b5aLinks p2b5aSample p2b5aTags
def p2b5aRootAt (token : Nat) : Bool :=
  let s := rootState p2b5aStock 4 token
  !dagAllowedRoot p2b5aWitnesses s.2.1 || dagLocal p2b5aMask p2b5aGoal none (dagKnownCloses p2b5aGoal p2b5aCuts) s ||
  dagRef 0 p2b5aStates p2b5aMoves p2b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5aRootAll_0 : treeBlock 0 16 p2b5aRootAt = true := by decide +kernel
theorem p2b5aRootAll : treeBlock 0 16 p2b5aRootAt = true := p2b5aRootAll_0
theorem p2b5aNodeAll : treeBlock 0 0 p2b5aCheck = true := rfl
theorem p2b5aRoots : dagCheckRoots p2b5aMask p2b5aGoal none (dagKnownCloses p2b5aGoal p2b5aCuts) p2b5aWitnesses (dagRef 0 p2b5aStates p2b5aMoves p2b5aLinks 0) p2b5aStock 4 = true := p2b5aRootAll
theorem p2b5aKnown : Known p2b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p2b4a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5aLower : Lower p2b5aMask p2b5aStock p2b5aGoal 5 := by
  apply lowerDag _ _ _ _ p2b5aAutos _ _ _ p2b5aKnown _ p2b5aRoots p2b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p5aMask : Word := 0xffffffff
abbrev p5aGoal : Word := targetWord &&& p5aMask
def p5aStock := projectDAGStock p5aMask sBase [0, 1, 2, 3, 4]
def p5aFact : Bound := (p5aMask,p5aStock,7,p5aGoal)
def p5aWitnesses := unpackWitnesses p5aStock [3590, 265733, 527875, 791041, 1057281]
def p5aCuts : List Bound := [p1b5aFact, p2a5aFact, p4a5aFact, p2b5aFact]
def p5aLinks : DagLinks := dagLookupLinks 0x244891220b970e0701 0x83307040692d592c402b302720091008001f 7 3 12 4 0 4
def p5aData : Forest := fun i => decodeNode 3 15 0x1985040925a64b081590272012402080f8 i
def p5aStates := dagTrace p5aMask p5aStock 6 p5aData
def p5aMoveCert : List (DagMoveRecord 256) := []
def p5aMoves := dagMoves p5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aAutos : DagMovesOK p5aMask p5aGoal 256 p5aMoves := dagMovesOfCheck (by decide +kernel)
def p5aSample : DagSample := (0x301c30110502c2c1e05038060702854301a0281c141a008242011,12)
def p5aTags := dagTraceTags p5aMask 12 (dagTagBases p5aStock 0x5353969e8bdce6b 0x511694928bc406a 12) 6 p5aData
def p5aCheck := dagCheckNode p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) 9 p5aStates p5aMoves p5aLinks p5aSample p5aTags
def p5aRootAt (token : Nat) : Bool :=
  let s := rootState p5aStock 6 token
  !dagAllowedRoot p5aWitnesses s.2.1 || dagLocal p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) s ||
  dagRef 9 p5aStates p5aMoves p5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aRootAll_0 : treeBlock 0 32 p5aRootAt = true := by decide +kernel
theorem p5aRootAll : treeBlock 0 32 p5aRootAt = true := p5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aNodeAll_0 : treeBlock 0 8 p5aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aNodeAll_8 : treeBlock 8 1 p5aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aNodeAll_m1_0 : treeBlock 0 9 p5aCheck = true := @treeBlock_merge 0 8 1 p5aCheck p5aNodeAll_0 p5aNodeAll_8
theorem p5aNodeAll : treeBlock 0 9 p5aCheck = true := p5aNodeAll_m1_0
theorem p5aRoots : dagCheckRoots p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) p5aWitnesses (dagRef 9 p5aStates p5aMoves p5aLinks 0) p5aStock 6 = true := p5aRootAll
theorem p5aKnown : Known p5aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p2b5aLower) p4a5aLower) p2a5aLower) p1b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aLower : Lower p5aMask p5aStock p5aGoal 7 := by
  apply lowerDag _ _ _ _ p5aAutos _ _ _ p5aKnown _ p5aRoots p5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p0b3aMask : Word := 0xaa00aa00aa00aa
abbrev p0b3aGoal : Word := targetWord &&& p0b3aMask
def p0b3aStock := projectDAGStock p0b3aMask sBase [1, 2, 4, 5]
def p0b3aFact : Bound := (p0b3aMask,p0b3aStock,5,p0b3aGoal)
def p0b3aWitnesses := unpackWitnesses p0b3aStock [3589, 265731, 532993, 804355]
def p0b3aCuts : List Bound := [p0b3a4aFact]
def p0b3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b3aData : Forest := fun _ => (0,0)
def p0b3aStates := dagTrace p0b3aMask p0b3aStock 4 p0b3aData
def p0b3aMoveCert : List (DagMoveRecord 256) := []
def p0b3aMoves := dagMoves p0b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3aAutos : DagMovesOK p0b3aMask p0b3aGoal 256 p0b3aMoves := dagMovesOfCheck (by decide +kernel)
def p0b3aSample : DagSample := (0,0)
def p0b3aTags : Nat → List DagSignals := fun _ => []
def p0b3aCheck := dagCheckNode p0b3aMask p0b3aGoal none (dagKnownCloses p0b3aGoal p0b3aCuts) 0 p0b3aStates p0b3aMoves p0b3aLinks p0b3aSample p0b3aTags
def p0b3aRootAt (token : Nat) : Bool :=
  let s := rootState p0b3aStock 4 token
  !dagAllowedRoot p0b3aWitnesses s.2.1 || dagLocal p0b3aMask p0b3aGoal none (dagKnownCloses p0b3aGoal p0b3aCuts) s ||
  dagRef 0 p0b3aStates p0b3aMoves p0b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3aRootAll_0 : treeBlock 0 16 p0b3aRootAt = true := by decide +kernel
theorem p0b3aRootAll : treeBlock 0 16 p0b3aRootAt = true := p0b3aRootAll_0
theorem p0b3aNodeAll : treeBlock 0 0 p0b3aCheck = true := rfl
theorem p0b3aRoots : dagCheckRoots p0b3aMask p0b3aGoal none (dagKnownCloses p0b3aGoal p0b3aCuts) p0b3aWitnesses (dagRef 0 p0b3aStates p0b3aMoves p0b3aLinks 0) p0b3aStock 4 = true := p0b3aRootAll
theorem p0b3aKnown : Known p0b3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3aLower : Lower p0b3aMask p0b3aStock p0b3aGoal 5 := by
  apply lowerDag _ _ _ _ p0b3aAutos _ _ _ p0b3aKnown _ p0b3aRoots p0b3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0bMask : Word := 0xaaaaaaaaaaaaaaaa
abbrev p0bGoal : Word := targetWord &&& p0bMask
def p0bStock := projectDAGStock p0bMask sBase [1, 2, 3, 4, 5]
def p0bFact : Bound := (p0bMask,p0bStock,6,p0bGoal)
def p0bWitnesses := unpackWitnesses p0bStock [3589, 265731, 528897, 795137, 1066499]
def p0bCuts : List Bound := [p0b3aFact]
def p0bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0bData : Forest := fun _ => (0,0)
def p0bStates := dagTrace p0bMask p0bStock 5 p0bData
def p0bMoveCert : List (DagMoveRecord 256) := []
def p0bMoves := dagMoves p0bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bAutos : DagMovesOK p0bMask p0bGoal 256 p0bMoves := dagMovesOfCheck (by decide +kernel)
def p0bSample : DagSample := (0,0)
def p0bTags : Nat → List DagSignals := fun _ => []
def p0bCheck := dagCheckNode p0bMask p0bGoal none (dagKnownCloses p0bGoal p0bCuts) 0 p0bStates p0bMoves p0bLinks p0bSample p0bTags
def p0bRootAt (token : Nat) : Bool :=
  let s := rootState p0bStock 5 token
  !dagAllowedRoot p0bWitnesses s.2.1 || dagLocal p0bMask p0bGoal none (dagKnownCloses p0bGoal p0bCuts) s ||
  dagRef 0 p0bStates p0bMoves p0bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bRootAll_0 : treeBlock 0 32 p0bRootAt = true := by decide +kernel
theorem p0bRootAll : treeBlock 0 32 p0bRootAt = true := p0bRootAll_0
theorem p0bNodeAll : treeBlock 0 0 p0bCheck = true := rfl
theorem p0bRoots : dagCheckRoots p0bMask p0bGoal none (dagKnownCloses p0bGoal p0bCuts) p0bWitnesses (dagRef 0 p0bStates p0bMoves p0bLinks 0) p0bStock 5 = true := p0bRootAll
theorem p0bKnown : Known p0bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bLower : Lower p0bMask p0bStock p0bGoal 6 := by
  apply lowerDag _ _ _ _ p0bAutos _ _ _ p0bKnown _ p0bRoots p0bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b3aMask : Word := 0xf000f000f000f0
abbrev p2b3aGoal : Word := targetWord &&& p2b3aMask
def p2b3aStock := projectDAGStock p2b3aMask sBase [0, 1, 4, 5]
def p2b3aFact : Bound := (p2b3aMask,p2b3aStock,5,p2b3aGoal)
def p2b3aWitnesses := unpackWitnesses p2b3aStock [3590, 265733, 535045, 805381]
def p2b3aCuts : List Bound := [p2b3a4aFact]
def p2b3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b3aData : Forest := fun _ => (0,0)
def p2b3aStates := dagTrace p2b3aMask p2b3aStock 4 p2b3aData
def p2b3aMoveCert : List (DagMoveRecord 256) := []
def p2b3aMoves := dagMoves p2b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3aAutos : DagMovesOK p2b3aMask p2b3aGoal 256 p2b3aMoves := dagMovesOfCheck (by decide +kernel)
def p2b3aSample : DagSample := (0,0)
def p2b3aTags : Nat → List DagSignals := fun _ => []
def p2b3aCheck := dagCheckNode p2b3aMask p2b3aGoal none (dagKnownCloses p2b3aGoal p2b3aCuts) 0 p2b3aStates p2b3aMoves p2b3aLinks p2b3aSample p2b3aTags
def p2b3aRootAt (token : Nat) : Bool :=
  let s := rootState p2b3aStock 4 token
  !dagAllowedRoot p2b3aWitnesses s.2.1 || dagLocal p2b3aMask p2b3aGoal none (dagKnownCloses p2b3aGoal p2b3aCuts) s ||
  dagRef 0 p2b3aStates p2b3aMoves p2b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3aRootAll_0 : treeBlock 0 16 p2b3aRootAt = true := by decide +kernel
theorem p2b3aRootAll : treeBlock 0 16 p2b3aRootAt = true := p2b3aRootAll_0
theorem p2b3aNodeAll : treeBlock 0 0 p2b3aCheck = true := rfl
theorem p2b3aRoots : dagCheckRoots p2b3aMask p2b3aGoal none (dagKnownCloses p2b3aGoal p2b3aCuts) p2b3aWitnesses (dagRef 0 p2b3aStates p2b3aMoves p2b3aLinks 0) p2b3aStock 4 = true := p2b3aRootAll
theorem p2b3aKnown : Known p2b3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p2b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3aLower : Lower p2b3aMask p2b3aStock p2b3aGoal 5 := by
  apply lowerDag _ _ _ _ p2b3aAutos _ _ _ p2b3aKnown _ p2b3aRoots p2b3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2bMask : Word := 0xf0f0f0f0f0f0f0f0
abbrev p2bGoal : Word := targetWord &&& p2bMask
def p2bStock := projectDAGStock p2bMask sBase [0, 1, 3, 4, 5]
def p2bFact : Bound := (p2bMask,p2bStock,6,p2bGoal)
def p2bWitnesses := unpackWitnesses p2bStock [3590, 265733, 530949, 797189, 1067525]
def p2bCuts : List Bound := [p2b3aFact]
def p2bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2bData : Forest := fun _ => (0,0)
def p2bStates := dagTrace p2bMask p2bStock 5 p2bData
def p2bMoveCert : List (DagMoveRecord 256) := []
def p2bMoves := dagMoves p2bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2bAutos : DagMovesOK p2bMask p2bGoal 256 p2bMoves := dagMovesOfCheck (by decide +kernel)
def p2bSample : DagSample := (0,0)
def p2bTags : Nat → List DagSignals := fun _ => []
def p2bCheck := dagCheckNode p2bMask p2bGoal none (dagKnownCloses p2bGoal p2bCuts) 0 p2bStates p2bMoves p2bLinks p2bSample p2bTags
def p2bRootAt (token : Nat) : Bool :=
  let s := rootState p2bStock 5 token
  !dagAllowedRoot p2bWitnesses s.2.1 || dagLocal p2bMask p2bGoal none (dagKnownCloses p2bGoal p2bCuts) s ||
  dagRef 0 p2bStates p2bMoves p2bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2bRootAll_0 : treeBlock 0 32 p2bRootAt = true := by decide +kernel
theorem p2bRootAll : treeBlock 0 32 p2bRootAt = true := p2bRootAll_0
theorem p2bNodeAll : treeBlock 0 0 p2bCheck = true := rfl
theorem p2bRoots : dagCheckRoots p2bMask p2bGoal none (dagKnownCloses p2bGoal p2bCuts) p2bWitnesses (dagRef 0 p2bStates p2bMoves p2bLinks 0) p2bStock 5 = true := p2bRootAll
theorem p2bKnown : Known p2bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p2b3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2bLower : Lower p2bMask p2bStock p2bGoal 6 := by
  apply lowerDag _ _ _ _ p2bAutos _ _ _ p2bKnown _ p2bRoots p2bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0aMask : Word := 0x5555555555555555
abbrev p0aGoal : Word := targetWord &&& p0aMask
def p0aStock := projectDAGStock p0aMask sBase [1, 2, 3, 4, 5]
def p0aFact : Bound := (p0aMask,p0aStock,5,p0aGoal)
def p0aWitnesses := unpackWitnesses p0aStock [7180, 269322, 531462, 799754, 1068038]
def p0aCuts : List Bound := [p0a1bFact]
def p0aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0aData : Forest := fun _ => (0,0)
def p0aStates := dagTrace p0aMask p0aStock 4 p0aData
def p0aMoveCert : List (DagMoveRecord 256) := []
def p0aMoves := dagMoves p0aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aAutos : DagMovesOK p0aMask p0aGoal 256 p0aMoves := dagMovesOfCheck (by decide +kernel)
def p0aSample : DagSample := (0,0)
def p0aTags : Nat → List DagSignals := fun _ => []
def p0aCheck := dagCheckNode p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) 0 p0aStates p0aMoves p0aLinks p0aSample p0aTags
def p0aRootAt (token : Nat) : Bool :=
  let s := rootState p0aStock 4 token
  !dagAllowedRoot p0aWitnesses s.2.1 || dagLocal p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) s ||
  dagRef 0 p0aStates p0aMoves p0aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aRootAll_0 : treeBlock 0 32 p0aRootAt = true := by decide +kernel
theorem p0aRootAll : treeBlock 0 32 p0aRootAt = true := p0aRootAll_0
theorem p0aNodeAll : treeBlock 0 0 p0aCheck = true := rfl
theorem p0aRoots : dagCheckRoots p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) p0aWitnesses (dagRef 0 p0aStates p0aMoves p0aLinks 0) p0aStock 4 = true := p0aRootAll
theorem p0aKnown : Known p0aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aLower : Lower p0aMask p0aStock p0aGoal 5 := by
  apply lowerDag _ _ _ _ p0aAutos _ _ _ p0aKnown _ p0aRoots p0aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b4aMask : Word := 0xaaaa0000aaaa
abbrev p0b4aGoal : Word := targetWord &&& p0b4aMask
def p0b4aStock := projectDAGStock p0b4aMask sBase [1, 2, 3, 5]
def p0b4aFact : Bound := (p0b4aMask,p0b4aStock,5,p0b4aGoal)
def p0b4aWitnesses := unpackWitnesses p0b4aStock [3589, 265731, 528897, 804355]
def p0b4aCuts : List Bound := [p0b3a4aFact]
def p0b4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b4aData : Forest := fun _ => (0,0)
def p0b4aStates := dagTrace p0b4aMask p0b4aStock 4 p0b4aData
def p0b4aMoveCert : List (DagMoveRecord 256) := []
def p0b4aMoves := dagMoves p0b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4aAutos : DagMovesOK p0b4aMask p0b4aGoal 256 p0b4aMoves := dagMovesOfCheck (by decide +kernel)
def p0b4aSample : DagSample := (0,0)
def p0b4aTags : Nat → List DagSignals := fun _ => []
def p0b4aCheck := dagCheckNode p0b4aMask p0b4aGoal none (dagKnownCloses p0b4aGoal p0b4aCuts) 0 p0b4aStates p0b4aMoves p0b4aLinks p0b4aSample p0b4aTags
def p0b4aRootAt (token : Nat) : Bool :=
  let s := rootState p0b4aStock 4 token
  !dagAllowedRoot p0b4aWitnesses s.2.1 || dagLocal p0b4aMask p0b4aGoal none (dagKnownCloses p0b4aGoal p0b4aCuts) s ||
  dagRef 0 p0b4aStates p0b4aMoves p0b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4aRootAll_0 : treeBlock 0 16 p0b4aRootAt = true := by decide +kernel
theorem p0b4aRootAll : treeBlock 0 16 p0b4aRootAt = true := p0b4aRootAll_0
theorem p0b4aNodeAll : treeBlock 0 0 p0b4aCheck = true := rfl
theorem p0b4aRoots : dagCheckRoots p0b4aMask p0b4aGoal none (dagKnownCloses p0b4aGoal p0b4aCuts) p0b4aWitnesses (dagRef 0 p0b4aStates p0b4aMoves p0b4aLinks 0) p0b4aStock 4 = true := p0b4aRootAll
theorem p0b4aKnown : Known p0b4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4aLower : Lower p0b4aMask p0b4aStock p0b4aGoal 5 := by
  apply lowerDag _ _ _ _ p0b4aAutos _ _ _ p0b4aKnown _ p0b4aRoots p0b4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b4aMask : Word := 0xf0f00000f0f0
abbrev p2b4aGoal : Word := targetWord &&& p2b4aMask
def p2b4aStock := projectDAGStock p2b4aMask sBase [0, 1, 3, 5]
def p2b4aFact : Bound := (p2b4aMask,p2b4aStock,5,p2b4aGoal)
def p2b4aWitnesses := unpackWitnesses p2b4aStock [3590, 265733, 530949, 805381]
def p2b4aCuts : List Bound := [p2b3a4aFact]
def p2b4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b4aData : Forest := fun _ => (0,0)
def p2b4aStates := dagTrace p2b4aMask p2b4aStock 4 p2b4aData
def p2b4aMoveCert : List (DagMoveRecord 256) := []
def p2b4aMoves := dagMoves p2b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4aAutos : DagMovesOK p2b4aMask p2b4aGoal 256 p2b4aMoves := dagMovesOfCheck (by decide +kernel)
def p2b4aSample : DagSample := (0,0)
def p2b4aTags : Nat → List DagSignals := fun _ => []
def p2b4aCheck := dagCheckNode p2b4aMask p2b4aGoal none (dagKnownCloses p2b4aGoal p2b4aCuts) 0 p2b4aStates p2b4aMoves p2b4aLinks p2b4aSample p2b4aTags
def p2b4aRootAt (token : Nat) : Bool :=
  let s := rootState p2b4aStock 4 token
  !dagAllowedRoot p2b4aWitnesses s.2.1 || dagLocal p2b4aMask p2b4aGoal none (dagKnownCloses p2b4aGoal p2b4aCuts) s ||
  dagRef 0 p2b4aStates p2b4aMoves p2b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4aRootAll_0 : treeBlock 0 16 p2b4aRootAt = true := by decide +kernel
theorem p2b4aRootAll : treeBlock 0 16 p2b4aRootAt = true := p2b4aRootAll_0
theorem p2b4aNodeAll : treeBlock 0 0 p2b4aCheck = true := rfl
theorem p2b4aRoots : dagCheckRoots p2b4aMask p2b4aGoal none (dagKnownCloses p2b4aGoal p2b4aCuts) p2b4aWitnesses (dagRef 0 p2b4aStates p2b4aMoves p2b4aLinks 0) p2b4aStock 4 = true := p2b4aRootAll
theorem p2b4aKnown : Known p2b4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p2b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4aLower : Lower p2b4aMask p2b4aStock p2b4aGoal 5 := by
  apply lowerDag _ _ _ _ p2b4aAutos _ _ _ p2b4aKnown _ p2b4aRoots p2b4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def prootMask : Word := 0xffffffffffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5]
def prootFact : Bound := (prootMask,prootStock,11,prootGoal)
def prootWitnesses := unpackWitnesses prootStock [3590, 265733, 527875, 791041, 1057281, 1328643]
def prootCuts : List Bound := [p3aFact, p5bFact, p4aFact, p1bFact, p2aFact, p3a4aFact, p5aFact, p0bFact, p2bFact, p2a5bFact, p0aFact, p0b3aFact, p0b4aFact, p1b2aFact, p2b5aFact, p2b3aFact, p1b5aFact, p2b4aFact, p0a1bFact, p4a5aFact, p1b3aFact, p1b4aFact, p2a5aFact, p4a5bFact]
def prootLinks : DagLinks := dagLookupLinks 0xb3902ce40b3902ce40b3902ce40b3902ce40b3902ce40b3902ce40b3902ce01b3706cdc0b3702cd81b3602cd80b3602cd80b3602cd80b3602cd41b3406cd00b3402cd00b3402cd00b3402cd00b3306ccc0b3302ccc0b310acc40b3102cc40b3102cc40b3102cc40b3102cc40b3006cc00b2f06cbc0b2f02cbc0b2f02cbc0b2f02cbc0b2f02cbc0b2f02cbc0b2f02cbc0b2f02cb81b2d06cb01b2a0aca41b2806c9c1b2702c942b2406c8c1b2206c880b2202c880b2202c880b2202c880b2202c880b2202c880b2202c880b2202c880b2202c880b200ac800b2002c800b2002c800b1f06c781b1e02c741b1c06c6c1b190ac601b1802c543b1406c482b1106c3c2b0c0ec282b080ac1c1b0702c0c4b0302c0c0b010abfc2afe06bf02afb06bec0afb02bec0afb02bec0afb02bec0afb02be81afa02be80afa02be80af906be40af902be40af806be00af802be00af802be00af802be00af802be00af802be00af706bdc0af702bdc0af702bdc0af702bdc0af606bd41af406bd00af402bd00af402bcc1af206bc41aef0abb81aec0aba04ae706b981ae506b940ae502b940ae502b940ae502b940ae502b940ae502b940ae502b940ae502b940ae502b940ae502b940ae502b940ae502b901ae306b881ae202b880ae202b880ae202b880ae106b840ae102b840ae102b801ae002b800ae002b800ade0ab741adc06b700adb06b6c0ada06b680ada02b680ada02b680ada02b680ada02b680ad80ab600ad802b5c1ad606b580ad602b541ad406b4c1ad302b442ad102b401acf06b342acd02b340acd02b340acd02b340acd02b340acc06b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acc02b300acb06b281ac906b240ac902b1c2ac606b102ac402b0c1ac302b0c0ac206b041ac102b001ac002b000abf06afc0abf02afc0abf02af81abe02af41abd02af40abd02af40abd02af40abd02af40abd02af40abd02af40abd02af01abb06aec0abb02aec0abb02ae81ab906ae40ab902ae40ab902ae40ab806adc1ab11aac40aae0eab41aad02ab40aad02aac2aaa06aa80aa906aa40aa902aa40aa512a940aa502a940aa406a900aa402a900aa306a8c0aa206a880aa202a880aa106a801aa002a800aa002a800aa002a800a9f06a7c0a9f02a7c0a9f02a7c0a9f02a7c0a9f02a7c0a9f02a7c0a9f02a781a9d06a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a740a9d02a683a941aa443a8d12a340a8c06a300a8a0aa241a8806a1c1a840e9f08a77169cc4a6b229889a582a95c1a4c2e9300a4c029300a4a0a9241a49029201a460a9141a45029140a450290c2a3f128f81a3e028f80a3e028f80a3d068e83a39068e01a38028e00a38028e00a38028e00a360a8d02a320a8c80a32028c80a32028c80a32028c80a31068c01a30028c00a30028b82a2c0a8b00a2c028a43a29028a01a28028a00a28028a00a28028a00a28028886a22028841a20068647a18068600a18028543a15028540a15028501a13068442a10068400a10028400a0f068381a0e028380a0e028380a0d068301a081281049ff167f039f22a7b459e32a764a9d90276409d90276019d70675c09d70275819d60275419d40675009d40275009d40275009d40275009d40275009d40275009d40275009d30674c09d20674809ce1273809ce0273809ce0273809ce0273809ce0273029ca0a72029c70671819c60270c39c3026fc49bf026fc09bf026f819be026f809bd066e449b9026e409b9026e409b9026e409b5126cc29b2066c029b0026c009b0026c009b0026c009b0026bc19af026bc09af026bc09ae066b809ae026b809ae026b809ae026b809ae026b809ae026b809ae026b809ae026b809ad066b409ad026b019ac026b009ac026a439a70a68859a20268809a20268419a00668009a00268009a002674399d02674099c0666c19990a66019980266009970665819960265419950264c29930264819910663c298e06638098e02638098e02638098e02634198426600497b165e42978065e00977065d42974065d00974025d00974025d009710e5c40971025c01970025bc196d0a5ac296b025ac09690a59c29670259819660258c39630258429600656479580655829560255809550655409550255409550253c694f02538194d0652449470a51429430a5042940064f4393b0a4e42938064dc1936064d41935024d40931124c40930064bc192f024b8192d064b0192a0a4a809270e494292502490192306488192202484192102484092102484092006478291d0647409171a45c09170245c09160645419140645009140245009140245009140245009140244c191302448191202448091106444091006440090f0643429081641c19050a4140905024101904024043900063f828fe023f028fb063e428f8063dc18f6063c848ef0e3bc08ef023bc08ef023bc08ed0a3a838e70e38468e10237448dc0636048d70635c08d40e34c18d20634418cc1632828ca0232418c70a31818c60231808c50631408c40630c18c30230c08c20630028bf062dc88b6062d808b6022d808b5062d408b5022d018b3062cc08b2062c418b0062c008b0022c008af062bc08ae062b808ac0a2b008ab062a428a9022a408a9022a408a51229018a30627c489f0227c089e06270289c0226c189a0626808970e25818940a25008940224c18920623068890e21c28850a2083882022041880061f4387c061ec187a061d848740a1b8686e021b4186d021a838670e19c08660619808640a18438600617c185f0217c085f02174285b0a15858540a144384f0a130384b0612c084a0612418490212408480612008460a11418430a10c08430210c0842061080842021041840061000840021000840021000840021000840020fc183c0e0ec1836160d80836020d02833060cc0833020cc0833020cc0833020cc0833020cc0833020cc0833020cc0833020cc0833020cc0833020c81831060c40830060bc182e060a45829020a40828060a00828020a008270609c08270209c08270209c08270209c08270209c08270209c08270209c08270209c08270209c08270209c08270209c08270209c08270209428240609008230608c08230208c08230208c08230208428200608008200208008200207c181f0207c081f0207c081e06078081e0206c38180e06008180206008160a05808160205028140205008140204c18130204c08130204c08130204c08110a044081102044081006040080e0a030280a0a02418080602008050e014080112004080102004080006000080001ffc17fd09ff407fd01ff407fd01ff407fd01fe447f709fd817f409fd007f401fd007f401fd007f401fd007f401fd007f401fd007f401fd007f401fd007f305fc817f105fb447ec05fb007eb05fac07ea05fa807e611f9807e601f9807e601f9807e601f9807e601f9417e501f9407e501f9407e111f7c27dd09f6c27d909f6407d805f6007d411f5007d401f5007d401f5007d401f5007d401f5007d401f5007d401f5007d401f5007d401f5007d401f5007d401f5007d401f5007d401f5007d305f4817d201f4807d201f4807d201f4807d201f4807d201f4807d201f4807cd15f1097bb25ee037b50dec057a725e6cc78e35e30278715dfc877919dcc676539d8057591dd54474d21d0ca73e15cc8c72d15c98772409c88271e11c68471809c58270935c0096fa19bc496f005bb826eb0dba036e11db6c66d02db3046c90db1446bd21ae836b419ac436ae0daa456a511a84469d11a64469121a383681359fc267c0d9d4766d2198ca65635930a6490d904863b198d4662f198a8562419868a612218249604157fc55fd097ec25ec3d784b5da1d73cb5c6256f0a5b2296ac759e35660659219620a57c315e435760d5c065691d594455d2156445541554c154a2551845450550c253e154ec35371149d052215474551a0d450651305438550d0540ca4ff113f814fc093dc54f2153b454dc4535c54d11933834c81931c14c2152f844b9152d444b20d2a884a61128844a00926c54971124c449109240148e091f124722918cf4610917c245919160145705154244e1d11c7442150f4543a0d0d454320d0b8442621084541e0d050a40f15018940114fdca3ea34f74d3da0cf40a3c91cef0d3b228eb453ac04eac13a80ce8c539f10e5c83901ce01037820d9d13583cd44734a1cd18433058c8cd31d18c5c631118c2093011cbf052f618ba0e2e11cb7c22de04b6c32d128b2872bb3cae812b31cabc42ab10a9852a600a80629c10a6c129128a2482821ca08027e109f412761c999025b2c95072492c9009236288b8822620855120d2082832080880861f8287b0c1d94c75831d11473441c22c70021bb146dc41b40c689219240620a178405a8e1584851d11393849d211a3444c710d18408b0f43838530cd50304c0ae4c26d3086541ecb0702c149e032800698001640001 0xbaa628bac034bac324baa318baa628ba6034ba8930ba6330ba4624ba4934ba201cba2330ba0040b9e63cb9c034b9e934b9c634b9c628b9a040b98034b98634b9a634b98634b80940b56040b7e934b7c634b3c318b9433cb96040b7a634b92324b94c3cb92936b78636b90025b8c040b90630b8a040b76634b88028b8601cb8e636b8c325b8a029b88040b8401cb86040b84028b82018b74325b7e319b80031b7a01db7e934b7c334b7a634b78324b76034b74935b38019b30340b72034b7004cb6e04cb42034b6a948b6c034b6af48b68031b66028b62040b6863cb60034b66628b5e028b5c01cb46931b6462ab62331b60035b5e034b5c034b5a018b5833cb56940b56c3cb54624b54948b50640b4e634b50940b5233cb50040b4e040b4cc40b48624b4a948b4a04cb44340b44340b48948b40940b42934b46936b44040b4293cb40930b3e34cb3c01cb3c330b3a040b3863cb2e034b3633cb38934b36028b34941b32040b3294cb2c028b30034b2e634b2e628b1c940b1cc48b2c340b2c628b1a024b1c034b24942b2a632b20042b28036b26032b12008b24934b22648b1e040b22948b20934b1e640b1e648b1c934b1a940b1604cb14040b18028b1663db1463db12c40b10030b10c4cb0e034b0e634b0e628b06c38a34620848314b0cf44b0a33d9ec041b0803db020359e6029b06c38a32620846314b04f449ec941b02935b0033dafe01aafc31492e019afa33caf804caf6040ae6c38a30620844314af4f44abe634af233dae4325a16041af003da12035ad8029abc942aee042aec01aaea012ae800eae6c38aba936a2e620842314ae4c42ab8942ae2342ae0314ad003192c019ade01192800da16c42adcc3dadac38ad8942ab6642ad6332ad4331ad2330ace025ab4942ad0631ace335acc042aca041ac8040ac6029ac401d92801aac2008ac0314abe629abc621aba620ab2331ab831ba2c314ab601fab401b92200f878009840008ab293491e019a6864ca6634c90864cab0040aa294ca2a62083e314aae314aaa03191601991400daaec58aac04caaa63191401aaa8008aaaf58aa8c58a2862083c314a26c3883a92ca24c3883892caa604caa4040aa203daa0031aa2648a9e03caa063ea9e03ea9c029a9c94ca9a92da9892ca9602ba94027876009836008834314832314a92c39a90c38a8e037a8c0339c602987400983000882e314a88035a84034a82008a8af44a88c58a86c38a8494ca82c4da6c640a6a64ca80034a7e034a70936a7c036a7a012a7800ea72c38a6e936a3a62082c314a76f449bc041a7403da5e0359b2029a72c38a3862082a314a70c39a6ec38a6c92ca36314a5c037a54033a6a02790e00f872009828008a68314a5203d90c019a6601190800da64f49a62f449bc941a6093ea5e935a5c62aa5a33ea5833da5633ca50031a54936a5263da50341a4e036a4c035a4a034a48029a4601d90801aa44008a4204ca40040a3e010a3c01096c329a38940a36640a3ac38a3892ca3662a826314a28620824314a26c3882292ca24c3882092ca30940a32940a34c38a3292c81e314a30c38a2e92ca2c63681c314a2c628a2ac4ca2a92c96031d81a314a2201da26f44a24c3881892ca28036a26f4481692c814620a24f4481292ca22634a2294ca2001aa1e314a1a94ca18940a1c028a1ac38a0e331a18f44a16941a1493da12935a0c33da1001ca08331a0e94ca0c940a0a328a0864ca0634ca04c549fa624a0234ca00c54a012509fe92c9f864c9fc01c9f634c9fa6299f8c389f63319f40109f234c9f2f449f063f9e26219e06209de33f9ca31f9c231b9ac3159a83149e894c9e49409f004c9ee0289ecc429eac3d9e8c389e69429da3319e492c9d83259e204c9e00409de04c9dc01c9d43259da94c9d89409d63289d46409d23409d0c549be6249ce34c9cc3409c8c549ca04c9c8f449c69349c492c9b464c9c204c9c001c9b034c9ae3409be6299bcc429bac3e9b8c3d9b6c3c9b4c389b29429b03319ae3259ac04c9aa0109a80409a692d9a492c9a232b9a032797231596a31496862096662099ec3999cc3899a33396431497062099831499631599431496e62099231499031598e31496231498431996c31596031495e62086a31498c92c98a64098a63098892c986314986c5498493497e33597a33497831498233598494c982940980f4497ec5897cc3897a94c978c4d976042974036972c5496c94097064896e63c8a801096cc58968c4896a948960634966c48968f44966c3896493696264295e62086831496264896094c95e94895c01a95a31495801a956314954330954f4494092c94893593e92c95262b95062194e62094c33094cf4493c92c94a620948648946632944630946c58944c4c94262093ac4894003093e948938c4893c03086631493ac38938c3893af44938c38932936864314936c39934c3893262090204c9000409300428e403688e00892e63c8e20408e003492294292c6328fe04292a03692803288c0089029428e293692692c92064292401092293491e6488fa0409200288f804091e94a90c6418ba02991c03491a0349180109166328be0359140328b8029888008916c588d80348b6029914c5891204c9100408d63348f60408d40348f404090e64c8d20348f204090e93690c63e90a04290803e8d00368b40298a60288840088ce0348cc3348f00408ca0348820088ee0408c80348ec0369060429040428ea0368b00289060349040288fa94090264c9006408fe6348fd2548a06408a0c3d8fa64a8f833e8f43198f63408f49408f23408f00408ee0408be9358ae02a8920088aa0288ec04c8ea0288e8c588e6c4c8e892d8e692c8dc62b8d66208cc3148620088e464c8e26408e06348def548dc9588da64c8966348969318d83328d23198d694c8d43348d29348d034c8ce3348cc94c8ca0348c80348c6c548bec408b89408ae0408c4c4c8a40248c2c428c0c408bc94e8b204e8ac0428900088bec588bc9548ba6488b00408b8c588b663c8aa0348b464c8b29548b06408aec588ac9548aa6348a83148a63408a004089803489e04c8960348a49498a204289c04089a0368940348a00408a20288a004289e03689c02889603489a028898042896036894028892340892c58890c5488893588e94c88c94088a048888c5888603c88464c882c5488001886004087e04285403684e01a85203487894285e04287c03687a03284c01a87893485c04085a04c876c54874c4285804087264c85604087293687004286e03e85003684a01a86c01086cc4d86a62086831486a94886894886494886602486492c86233486294c85c94086064085e63485c64a85a33d85831985894085634085464c85263485034c84e94c84c94084a64c83c62082431483ac3882292c838c3882092c844940846940848c3884692c81e314844c3884292c84063681c31484062883ec4c83e92c81a31483af44838c3881892c83c03683af4481692c814620838f4481292c834c48836948832c48834f44832c3883093682e62082e94882a64082834082cc3882a92c82862a826314826640822f44820c3881892c824036822f4481692c81a629814620820f4481292c81e64081c63481a94c818f44816c3881494181292c8103408103147ac6206e231450a00f3ec0093040087aac3877493772292d6e092c5c463753862b5086273ea6213026207a8c3877093772092d6de92c5c063753262b5066273e86213006207f89406dc6202fe31480a9406da6202fc3146d831466403550400f3e60092fa00880ec3880c93780a92c6d631480803761402b50200f3e40092f8008806c39804c388023338003316d43147fe0377fc0337fa03161202950000f3e20092f60087f8c387f69377f492d7f292c7e86367f03276d23146620377ee02b7ec0274fe00f3e00092f40087ea3256d03147e26497926416ce6207d23492f031479064175262571e6216cc62052e31f4f831b3dc3152ee3147e86287e033d6ca3144f600f3da0092ec00878e6407e63417e43147d60494f40194ee00d7e32507e094a7b492c71c6207323417de3157dc3144f201b4f00197da0137d800f4ec00d3d80092ea0087d664978c6417506254ee01a7d40087d32507b292c74e6256c86203d63144ec01a7d00087c863d6c66207b833d2e83147cec4c74c62571a6216c462052831f4ea31b3d43152e63147ce92c7cc3277183156c23147be0275ae01d5260134e800f3d20092e40087ccc587ca3147bc03d4e60194e000d7c92507b092c7166207c63157c43144e401b4e20197c20137c000f4de00d3d00092e20087bec587bc63d74a6254e001a7ba0087b92507ae92c7486256c06203ce3144de01a7b60086be92c2e06206bc92c2de6207b463d6ba6207b233d2dc3147b06316b86207ae3312da3143cc3152d83146b66202463147aaf447a8c3878a94377e93771492d6b492c65e64360e63752062b4dc6273ca6212d66207ac0367aaf447a693f71292d6b292c68463f51e62b4da6273c86212d46207106216b062051c31f4d831b3c63152d23147a8f447a493f70e92d6ae92c68263f51a62b4d66273c46212d06202ce6206ac92c3c26207a6c3870c92c2ca3147a4c3870a92c2c83147a6f447a4c3870892c7a264279c63679431d2c63147a26207063146580354d400f3c00092c40087a0c3979ec3879c62070431479a0377980337960316080294d200f3be0092c20087023144d000f3bc0092c000879492c7003144ce00e79294178a92c7883492bc314793250790f4478e33e78c03f7860315a801d3b80092ba00878b25078433d2b831478925078694178492c3b631478202b78000877e92c77c33d2b631477f25077a3312b431477d25077a92c3b431477802b776008775250770f447663312b231477525076ec487643312b03147729487620253b20092ae00877125076cc487603312ac31476ef4476cc3876a93676862063a0435e60373b00092aa00876894875e3252a8314767250764f44762c4d760c3875e92c6343435e03373ae31475c04375a0427580377560367540086fe92c2a63146fc92c7366402a4314752f446fa62075003f74e03d4cc01b3ac0092a200874cc386f862073434074a0337480314ca01b3aa0092a0008746f45744f446f631474204374003f73e03d62a0354c800f3a800929e00873cc3973ac3873893773692c73462a7323336f431473003772e0335d602b4c600f3a600929c00872cc3972ac386f23147280377260337240315d40294c400f3a400929a0084343196f03144c200e723250720f44714c384c06252966206ee34e6ea3426e631e723250712c3870c94a6fe9324be62529462071893571092c58632b4bc3193a031529231472125070ec3870a94a6fc9324ba62529062071f25071c6486fa62458234d57c32971af44718c5871663c6f862458034157a329715250712f44710c4d70ec3870894a4b862528e6206ec3426e83366e431e70cf4470ac3870892c70664270463670262a70031d28c3146fef446fcc386fa9426f89366f66426f46406f26366f031d28a3146ef2506ec62057601f39e0092880086eb2506e862057401f39c00928600839a0092840086e72506e492c6e0f446dec386ce9436c69376b492c6246435ce63757262b3966212806206aa3436a63376a232b69231f6e20366e0f446dc93f6be92d6b292c68063f57062b55862739462127e6206a032b69031f6c26296b062056e31f39231527c31469e01f68e0136def446da93f6bc92d6ae92c67e63f56c62b55662739062127a62069c32b68c31f6dcf446dac386ca9426d86426d66406d46366d26346d031d2783146cf2506ccf446ca64a6ba6205663416c833d56031d27631469a04169601d6c72506c4c386c294c6b86205643356c033155e31d27431469803569401d6bef446bcc386ba9426b893655c6292726206b601a6b4f446b2c386b09416ae92c67c63f6206375ca62b38e6212706206a83376a432b68a31f6ac01b6ab25069a6416a862061e34126e3146880126a72506986356a46205c833526c3146860126a32506a0f4469ec4d69cc3869a94269893669664269463655a32926a314693250690f4468ec4d68cc3868a92c61e6425c863655a62a30662038c314688042686036684c3868092c386620682c3867e92c384620684f44682c3867c92c38262067a342672336680f4467ec3867c92c38062067834266c33666a32a67a6206783144b600f37e008676c39674c3867262067033366e33166c3144b400f37c00866a3144b200f38800937a00866925065e92c65064962462037831465634966925066694b66092d65c92c65a64b63c62b63262762862162262066725066464066263464e34965434966125064c64965f25065cf4464a63d62062037631465b25064864965834065725665494963062665231465125064e94b64c92d64a92c64864b62e62762c62662662064634b64432b64232764031563e31461c04b55402737400863d25063a95463894a63694863402563325063064a62e64962c64862a34062925058294d626648625250622f4456664162062037231461e04161c64961af4460e92c5fe63d5ce62037031460633d61b25061694b61092d60c92c60a64b5e862b5de6275d26215cc620618040616f4461464c6126345fc33d60433d610f445fa63d60f25060cc385f86315ca62036e31460af4460263e5f663d5f463c608334606f5660493d6026565dc6266003145ff2505fc94b5fa92d5f892c5f664b5f464a5da6275d86265d06205f234b5f032b5ee3275ec3155ea3145c604b55202736c0085e8f445e69545e493e5e293c5e00255def445dc63e5da63d5d863c5d634c5d43345d2f445809415d063c5cf2505ccc385646355ca62036a3145c80355c663d5c52505c0f445a06315726203683145c52505bec4859e6315706205c29485ae63459c32558631556e3145c12505bcc4859a63156c6205a433158431556a3145bef445bcc385ba9365b06425ac6205683144b000f3660085b833d5b633c5823155663145b43315b233058031556431457e6215626205b06485a833559831957c3155603145ae94c59631957a31555e3145ac94859462555c6203643145aa9485a86405a693c5a4c545a23145a125059ef4459cc4d59ac3859894259693659492c57862059234359034258e33758c33658a31558831455002543e01b43e00f362008586f59584c55582c4e580c4257ec3857c94e57a94257863057604e574042573250570f4456ec4d56cc3856a94956894856694256493656292c56064255e63655c62054e31936031455a02955892c35e62055692c35c620558f44556c3854e62935a62054434253a33655464955263d55062554e62054cf4554af4454833f54633d5443144ae00f358008542c39540c3853e33353c33153a3144ac00f356008539250532f44520c384aa31935431453925051ec3851694850e93053602452693551c92c53464853325051ac3851494850c93053002452f25052c64a52a648528f44526c5852463e52263c52125051ef4451cc4d51ac385129484a8319352314518024516f44514c3851292c51063635000850ec3850c92c34e008509250506f444dcc384c092c4aa62934a62049434e46e34241431450a0425092504dac384be92c3486204123144e89354d892c4bc62034631447403546603444e02b41c0094100085072504d6c384ba92c34462040e3144f6c4e50494e50294c5009424fe94048c04e4640424fc0294fa02840c0084f92504f69564f464a4f26494f06484cc62544804d4ee04a4ec04849804148604044202940a0084eaf444e8c584e663e4e463d4e263c4ca6254460414e003e4de03c47203545e03444002940800848434e45c3424063144dd2504daf444d8c4d4d6c384b892c4a862934262048234245a3364043144d464e4d26424d06364ce31c48004e4580424020084ccc4e4cac424c864e4c664c4c46424c231c47e04e45604243c03543203443e01d43401c4000084c12504bef444bcc4d4bac384b892c34062047c34245433643032a38a3144b634e4b43424b233647a04e4520423fe0083fc0084b0c5443e6313fa0084ae34e4ac34247804e45004242e0344ab2504a892c43a02b3f800849634e4703424a604e4a404c4a20424a004049e03649c03449b25044894d49894149605643802a42a02641a008495250492f4b490f4548ef4448c64b48a64348863f48663548462148262048034b47e31b47c31447a04b47801b33e008476f44474c5844694147293547005643602a42802641800846f25046cc4b46ac39468c3846694c46464b46263746063345e62945c62145a62045834b45631b45431445204b45001b33c00844ef5944cc5544ac54448c4e446c42444c3844294e44094243e63143c62543a31d43804e43604242602441600843432543231943031442e01942c00f34c00933a00842a34e42834242633442404e42204c42004241e04041cf5941a34e418342416336415250412f44410c4d40ec3840c94b40a94340893740692d40492c40264b40062738a6203fe3433fc3373fa32b3f831d2823143f604b3f40423f20363f00273ee0193eb2503e8f443cac3839692c37864e37064236863635462a34a62633834e3283423123263ec0423eb2503c8c3839492c38664a35e6323486263d29353c692c3b262b3a062139262034631a3e92503c4c3839092c38464a35c6323446263dac4e3e694e3e494c3e29423e094033604e3260423de02831001a3dd2503da9563d86493b86413ac6253d63483340403d4f443d2c583d063d3aa6253ce33c36463433234e32434230e3263cc0262460183cb2503c8f443c6c4d3c4c3838e92c38264a37664236e63635262a34262633034232233630c3263c20193c064e3be6423bc63632e04e32004230a0263ba01c3b89413b63483b433c3b2f593b0c543ae3303acc4e3aac423a864e3a664c3a464232c04e31e0423180343080263a201c3a0f5934062430632439e04e39c04239a036398010397250394f44392c4d390c3838e92c38064a37264236a63636062a35a62632a34231c33631632a38c01d38a011388336386f44384c3838292c38062037e34237c33637a32a37925037662037433d37231437125036e62036c33136a31436925036694836462036232536031435ef4435cc3835a62035834235633631401135525035292c35064834e62434c33634b250348f44346c4d344c3834292c34062033e34233c33633a32a28231433925033664b33463533262133062032e34b32c31b32a31432925032664b32462132262032034b31e31b31c31431a32531831931631431400822232431325031094b30e92d30c92c30a64b308627306620302f44300c382f09432e89372d692c2bc6432b66372b262b29662128062026034325833725232b23831f22e31b304036302f442fe93f2e092d2d492c2ca63f2b062b2a662729462127e62025032b23631f2e46292d26202ae31f29231527c31424e01f234013300f442fc93f2de92d2d092c2c863f2ac62b2a462729062127a62024c32b23231f2fef442fcc382ec9422fa6422f86402f66362f46342783142f201d2f12502eef442ec64a2dc6202ea33d2ba3352a231927631424a04125e0352e92502e6c382e494c2da6202e23312a03192743142480352e0f442dec382dc9422da9362a86292726202443292d801a2d6f442d4c382d29412d092c2c663f2b86372b462b28e62127062026633f25c33725632b23031f22c31b2263152ce01b2cc00f2caf442c8c382c692c28c6202c43422c23362c032a2be0112bd2502ba6352b86202b72502b46202b32502b0f442aec4d2acc382aa9482a86202a6f442a4c382a29422a093628a62029e34229c34029a336240029298011297250294f44292c4d290c3828e92c28c64a28a62622a31928804228603628402a282012280f4427ec3827c94127a92c27863f27663727462b27262127062026433f25a33725432b23e31f23c31b22431526e03726c02b26a01f26801326692c26462026202a26125024a64125e63525c62025a314259250248635256620254314253250250f4424ec4d24cc3824a94224893624692c24462024232524031923e31423c62023a040239250236f44234c4d232c3823092c22f25022c92c22a62022802a22692c22462022231a21ef4421cc3820c9431fe9371e492c1ca6431c26371bc62b19e62118462015c34313e33712032b0ec31f0da31b0a231506231422003621ef4421a93f1f092d1e292c1d863f1ba62b1ae62719c62118262016a33f11e32b0fc3270ea31f0d831b0a03150603141fa6291e06201b831f19a31518031411c01f0e80130d600f09e00905e00821cf4421893f1ee92d1de92c1d663f1b662b1ac62719862117e62016833f11a32b0fa3270e631f0d431b09c31505c31421af44218c3820894221664221464021263621063417c31415604313803720e01d0d200f09a00905a00820d25020af4420864a1ec62020633f20433d1c83351aa31919631517a31411404120203f20003d10e01d0e40130d000f0980090580081ff2501fcc381fa94c1ea6201f83331f63311a83191943151783141120351f40331f203110c01d0e20130ce00f0960090560081f0f441eec381ec9421ea9361b262917662015234313433710a3290cc31b0943150543141e801a1e600e1e4f441e2c381e09411de92c1d463f1c66371c062b19262117462016633f15033713232b0e031f0ca31b0923150523141dc01b1da00f1d8f441d6c381d492c1906201d23421d03361ce32a14e0431300370c801b1cc0110900090500081cb2501c86351c66201c403d10801f08e00904e0081c32501c06201be03110601f08c00904c0081bd2501baf441b8c4d1b6c381b49481b262014804312a0371b002508a00904a0081aef441acc381aa9421a893618e6201a63421a43401a23361460431280370c601b1a001108800904800819f25019cf4419ac4d198c3819694319493719292c19064a18e62614434312633710032b0c431908631504631418c04218a03618802a186012184f44182c3818094117e92c17c63f17a63717862b17662117462016433f14233712432b0fe31f0f831b08431504431417203717002b16e01f16c01316af44168c3816692c1646201403431223370c231b08231508031416204216003615e02a15d25015af4b158f4415664b11464115463f15262115062014e34b14c33f14a33d14831f14631b14431514231414004b0f601b0c000f07e00813f25013cc4b13ac3813864b11263513663313462113262013034b12e33312c33112a31f12831b12631512431412204b0f401b0be00f07c00812125011ef4411cc4d11ac3811894911694811494211293611092c10e64210c63610a6201083431063371043271023251003150fe3140f20190bc00f07a0080fcf440fac380f86200f63430f43370f23290ba31b0783150763140f00420ee0360ed2500eaf440e8c4d0e6c380e49430e29370e092c0de6480dc6240b800d0740080db2500d8f440d6c4d0d4c380d294b0d09430ce9370cc92d0ca92c0c864b0c66270c46200c234b0c03430be3370bc32b0ba3270b831d0723150703140b604b0b40430b20420b00370ae0360ac02b0aa02a0a80270a60090a40080a32500a0f4409ec4d09cc3809a94b09894309693709492d09292c09064b08e64308c63708a62b08862708662108462008234b08034a07e34207c33607a32a07832707632607431e07231b07031a06e04206c03606a02b06802a06601f06401a062f44060c3805e94105c92c05a63f05863705662b05462105262005033f04e33704c32b04a31f04831b04631504431404203f04003703e02b03c01f03a01b03801303600f034009032f44030c3802e94102c92c02a63f02863702662b02462102262002033f01e33701c32b01a31f01831b01631501431401203f01003700e02b00c01f00a01b00801300600f00400900200800003f 18 6 13 11 0 7
def prootData : Forest := fun i => decodeNode 11 24 0x1925c63145bd4985b11985b149a5a519859502059449a59231459031a58c31a58b02056e61e56c49b56a31856831b565192d65014d6502056402056301456300c562018d6049a55d19a55d31a55c19255c01a55b49ad5a01a55002654b02654701a5327a453131e529314528315526198d2601ad2601a52501a52400c52319e50c61e50a4a44fe19e4f70204f50204f36204e90264e54a44e049b4dc0204db49e4da4984da1a64d119849602049549a4900144904a0c8e4a648a01a48531447e31446931946101b46101946149a45f4a445e49a45a32445949a4574a045301445331ec4f31ec4b62044962644431442f7a240719ec0701ec0761c4067a240549ac0519ec0500d40318a40119e4000263ff0203fe7a23fc19ebfc01ebfc0213fb00d3fb0093fb0073fb61c3fa6213f91a13f918a3f9008bf961ebf861c3f84a13f81993f8198bf81983f8318bf719abf70213f7020bf70203f7014bf700ebf70043f718a3f6314bf5310bf53103f518dbf500fbf500dbf549a3f10203ed62c3e60263e17ac3df62c3de0263cd0203cc3243c731f3c401f3c44a63c2496bba4963ba015bba013bba61cbb661c3b601bbb6019bb67a23ae62c3ad61c3ac4a63ac626bab01a3a101a3a001b39f00939f00739f7a239d01eb9d61c39c61cb9b61c39b49639b013b9b18a39a008b9a7a4b997a239949f39949ab9931539919f39919eb9919e39949b39831eb981a0b9801b39801ab9801a398014b9800eb9800439802639402039300839000838e61c37b49637b31537b61c36c49636c61c36a49636a31436649636201b35b7a235a7a23584a634b00d33b18a33801433461c3337a23324a0b3249eb3249ab3200e32e4a63284a03281943283263251a632462a3231a632292831e49631c00e31a314b1761c316198b160083157a230d02630c01430c62130b61eb0b61c30b4a130b49630a02630902030702630600e3064a62ff4a02ff1942ff3202fc1a02fa62a2f91a62f81a02f80262f57a22f449a2f44962f20262f000e2f0314aed6212ec61f2ec61eaec61e2ec61c2ec4a12ec198aec192aeb0262ea0082ea0202e7496ae24962e2195ae2193ae261cade61c2de199ade18a2dd18aadc18a2dc18a2db18aada18a2da4962d63182d54962d462a2d24a62cc4a02ca7a22c962c2c861c2c74a62c7626ac50212c501b2c562a2c43242c231e2c162c2be4a42b87a22b561c2b549b2b53242b14a62b04a42af00d2a618a2a400d2a118a29f7a229c315a9b310a9b31029b7a229931029632429462c2936262923102920182904a428f01828e7a228a61c28a61ca8961c28931028902128231e28131928001b28001928049627e00827d49a27c01427c4a527901a27801a27700827662c27462c27102627102027049b26431f26402126401f26401a24c01424c32624732024731a24792a24632524419f2441a02414a02401a024002023e02023d026239014239496a3449623432623332023331a2337aa2324ac2323262311992304a622e19a22d49a22c1a622c19a22c4a622b01a22a01a22962a22862622762122662022662c2244aa22232422262c22131e22132621f4aa21d32021d62c21c4aa21c31a21c18a21b1a021a4a4a1401421302121201b21201421201421102121001b21001421062c20d62a20c4a62074a020702420662c20501e20532620162a1fe00c1fd0211f301b1f10191f149a1ee62a1da6211d949b1d40211d401f1d46269cd4a41b34a41b10121aa4961a94a619f32019c31a19c32519b19e99b4a01971a019732619431a1941a61904a61894a018932618561c17d49617d61c17b49617b31417749617301b16c7a216b7a21694a41587a215661c15649b1564a415561c14f49614f31514f32014601b1417a21407a213e32013d31a13d4a613b7a213961c1394a093949613918a11e61c10b49b90b49610b01b90b61c90a61c10a19990a19890a01b90a01990a01890a61c10949b9094969094961091939090159090139091929083141051a090418a1049281034a510318a90318a1030099030079033249020041029281010041014960fe62c0fd18a0fd9280fc18a8fc18a0fc0098fc0078fc62c0fb31e8fb0040fb9280fa0040fa31e8f719e8f73188f61988f601b0f37a20f27a20f07a20eb61c0eb3100ea61c8e961c0e93100e901b8e90198e90188e94960e79280e57a20e519f0e501f8e59280e49280e34a08e34960e30158e30040e39280e19280e04960e00158e00040e09280de4a40dd9280dc7a20db61c0db49b0db4a40da9280d97a20d96268d961c0d94960d90218d90210d901b8d901b0d90040d97a20d601f8d601e8d661c0d50198d50188d57a28d47a20d40218d401f8d401e8d461c8d361c0d349b8d34960d33150d31998d301b8d30198d361c8d261c0d201b8d20198d20188d29280cf9280cd9280cc3240cc7a20cb62c0cb31e0cb9280ca7a20ca6268ca61c0ca7a20c961c0c94960c93210c931b0c93150c918e8c97a20c861c0c84a10c849b0c83210c83200c831b0c818e8c89280c73100c79280c63100c69280c44960c401b0c37a20c27a20c07a20bf61c0bf3210bf3200bf31b0bf31a0bf18e8bf9280be7a20be3250be19e8be9280bd61c0bd4a60bd1988bd7a20bc61c0bc4a10bc49b0bc00d0bc7a20bb61c0bb4a08bb4960bb00d8bb9280ba3100ba9280b93100b99280b87a20b86268b861c0b84a10b849b0b83210b831b0b89280b77a20b76268b761c0b74960b70210b701b0b77a20b461c0b47a20b361c0b34960b33100b218a0b261c8b161c0b13100b11998b11988b118a0b118a0b09280ad9280ac3200ac31a0ac9280aa9280a97a20a99280a81a00a892b0a74a48a718a0a79280a64a58a64968a64960a63258a61a58a61958a61938a618a8a618a0a69280a54aa0a54a50a54a40a50128a59280a43250a43248a43240a41a00a49280a33240a39280a27a20a23100a20208a23248a192809e02009e7a209d32609d31a09d7a209b92809a61c09a7a209919a0997ab09849e89832b09818a0989280974a58974968974960973258973250971a589719589719389718a89718a0977a20964aa09649f09649e0960128967a209531f09531e89531e0951a609519a0957a209431e09492809361c09331009301a89331e8929280904a408f92808e7a208c61c08c49b08c19e88b19e08b19888a19808a3240884a60874a40864a408532008549e08462a08318a0839280827a208262688261c0824a108249b0824960821a18821a108219b88219b08218a88218a0827ac88162a88162708162108161c0814a70814a10813180810270810210819280807a208062688061c0804a48804a40804a108049b08049608032108031b0803100800148807a207d61c07d32487c31e87b31287a31007a7a28797a207919f87919e87918a07961c87861c07819987819887818a0789280760120763240759280740120749280733250733240737a207262c07231f07231e0729280717a207162687161c0710120717a207061c07049607031b07061c06f49606f02106e92806d92806b4a706a4a606a4a106a4a006a01486a01406a9280694ab0693250693248693240690250690240697a206862c06831f06831e86831e06801f06801e0689280667a206662686661c06632706532106531b06518e06562706462106432706432606432106418e0649280637a206362686361c0634960631a70621a106219b06262a05f1a705e1a105e92805d49605d02705c02605c02105c02005c01b05c01a05c92805b4a085b02b05b92805a7a585a7a285a7a205a32585a32185a31f85a31a85a31085a31005a1a585a18d85a18a05a02585a00d85a7a205962c05949a85902b05992805862585861c85861c0584a605832585831b8583198583148583108583100581a585818d85818a05802585800d8587ac85762a85762a05762705762105761c0574a70574a105731885731285718e85702705702105719285618c85618a05600c8560078561a70551a105519a0550270550260550210550200557ac8541a70541a105419b0549280537a205362685361c0534a58534a185349b8534968534960533258533138531a185319b85319585318e85302585302105301b05301385300c85302105292805192804f4a704e4a604e4a104e4a004e01404e92804d4ab04d32484d1a404d7a204c62c04c31e84c19e04c01304b92804a7a204a62684a61c04a00c84a32704932104931b04900e0494a08481a404819e0477ac84662a04619804662704562104532704532604532104500e0457ac84402704402104401b0440080449280437a204362684361c04349604300e84300884319b0427a204161c0414960413100411a104119b04119504192804031004019e84018a04092803f31003f19883f18a03f92803e4a403e31003e19283e18a03e7a203c61c03c31003c1a103c19b03c92803b49603b32403b31203b19b03a9280397a203962683961c0394960393100391a103919b03919503992803832583831a8383108383100381a583818d83818a0389280373258373108373100371a583718d83718a03719283518c83518a0350040359280334a583349683349603332583331383331003301b0327a20317a202f7a202e61c02e32102e32002e31b02e31a02e00e82e92802d7a202d32502d19e82d92802c61c02c4a602c19882c7a202b61c02b4a102b49b02b00d02b7a202a61c02a4a082a49602a00d82a00782a7a202961c0294960291a102919b02919502900882992802831a8283100289280273100279280267a202662682661c0264a40263100267a202561c0254a102549b0251a10251a002519b0250088259280247a202462682461c02449602432502431302402102401b0240150240090247a202361c0234a082349602331f82331b82331582331082331002301b82301582300f82300982349602231002201502292802131a82131002118a02192802031002018a02092801f7a201f62681f61c01f4a101f49b01f49601f31001f19281f18c81f18a01f31001e02001e92801d7a201d62681d61c01d49601d92801c49601c31001c01501c49601b31001b18d01b01b01a7a20197a20177a201661c01632101632001631b01631a01600e8169280157a201532501519f81519e81501f81501e81592801461c0144a60141998141988140198140188147a201361c0134a101349b01300d0130070137a201261c0124a081249601200d8120078127a201161c0114960111a101119b01119501100881192801031a81031001001e81092800f31000f01880f92800e7a200e62680e61c00e4a400e31000e01280e7a200d61c00d4a100d49b00d1a100d1a000d19b00d00880d92800c7a200c62680c61c00c4a180c49b80c49600c32500c31300c02100c01b00c01500c00900c7a200b61c00b4a080b49600b31f80b31b80b31580b31080b31000b01b80b01580b00f80b00980b7a200a61c00a49600a31000a02100a01b00a01500a9280097a58097a200932580931f8093108093100091a580919f80919e80918f80918d80918a80918a00902580992800862580861c0083258083198083108083100081a580819980819880818f80818d80818a80818a0080258089280077a200762680761c0074a48074a40074a100749b00749600732100731b0073100071a180719b80719380719280718a80718a0077a200661c0063100061a180619b80619480602100601b0069280057a200562680561c0054a180549b8054960053240053120059280047a200462680461c0044a58044a180449b8044968044960043258043138043100041a58041a180419b80419580419380418e80402580402180402100401b80401b0040158040150040138040048040040049280037a200362680361c0034a58034a180349b80349680349600332580332180331b8033158033138033108033100031a58031a50031a100319b00319500319380319300318f00318d80318d00302100301b00301580301500300f80300d0037a200261c0024a080249600231f80231b80231580231080231000219f80219b80219580218f80218d80218a80218a00201f80201b80201580200f80200d8020098020078020048027a200161c0014a080149600131f80131b80131580131080131000119f80119b80119580118f80118d80118a80118a00101f80101b80101580100f80100d80100980100780100480100400101f800 i
def prootStates := dagTrace prootMask prootStock 10 prootData
def prootMoveCert : List (DagMoveRecord 256) := []
def prootMoves := dagMoves prootMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootAutos : DagMovesOK prootMask prootGoal 256 prootMoves := dagMovesOfCheck (by decide +kernel)
def prootSample : DagSample := (0x1502c020705024582d050682c1a1508c580e180c4540e0182464260602406110e06878360b05c0c0e030984231028346423150ac54261e044643a1c0e80a070184c060b120980607150a40a25190d848250301c2c361088c42250b0780a15150e842290503806230e0783019,48)
def prootTags := dagTraceTags prootMask 48 (dagTagBases prootStock 0x12913762f7340c8790e824e3bd6a4a6480bb5151e9137dcacf53e77f2eaef2ac9e9ddb55 0x93d117e2b330049384e02483bb4b03a0802b150be8925cc2ae74e74dacac4024181d4354 48) 10 prootData
def prootCheck := dagCheckNode prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) 1495 prootStates prootMoves prootLinks prootSample prootTags
def prootRootAt (token : Nat) : Bool :=
  let s := rootState prootStock 10 token
  !dagAllowedRoot prootWitnesses s.2.1 || dagLocal prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) s ||
  dagRef 1495 prootStates prootMoves prootLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_0 : treeBlock 0 64 prootRootAt = true := by decide +kernel
theorem prootRootAll : treeBlock 0 64 prootRootAt = true := prootRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_0 : treeBlock 0 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_8 : treeBlock 8 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_16 : treeBlock 16 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_24 : treeBlock 24 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_32 : treeBlock 32 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_40 : treeBlock 40 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_48 : treeBlock 48 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_56 : treeBlock 56 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_64 : treeBlock 64 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_72 : treeBlock 72 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_80 : treeBlock 80 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_88 : treeBlock 88 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_96 : treeBlock 96 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_104 : treeBlock 104 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_112 : treeBlock 112 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_120 : treeBlock 120 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_128 : treeBlock 128 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_136 : treeBlock 136 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_144 : treeBlock 144 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_152 : treeBlock 152 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_160 : treeBlock 160 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_168 : treeBlock 168 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_176 : treeBlock 176 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_184 : treeBlock 184 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_192 : treeBlock 192 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_200 : treeBlock 200 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_208 : treeBlock 208 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_216 : treeBlock 216 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_224 : treeBlock 224 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_232 : treeBlock 232 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_240 : treeBlock 240 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_248 : treeBlock 248 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_256 : treeBlock 256 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_264 : treeBlock 264 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_272 : treeBlock 272 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_280 : treeBlock 280 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_288 : treeBlock 288 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_296 : treeBlock 296 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_304 : treeBlock 304 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_312 : treeBlock 312 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_320 : treeBlock 320 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_328 : treeBlock 328 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_336 : treeBlock 336 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_344 : treeBlock 344 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_352 : treeBlock 352 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_360 : treeBlock 360 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_368 : treeBlock 368 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_376 : treeBlock 376 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_384 : treeBlock 384 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_392 : treeBlock 392 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_400 : treeBlock 400 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_408 : treeBlock 408 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_416 : treeBlock 416 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_424 : treeBlock 424 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_432 : treeBlock 432 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_440 : treeBlock 440 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_448 : treeBlock 448 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_456 : treeBlock 456 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_464 : treeBlock 464 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_472 : treeBlock 472 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_480 : treeBlock 480 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_488 : treeBlock 488 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_496 : treeBlock 496 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_504 : treeBlock 504 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_512 : treeBlock 512 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_520 : treeBlock 520 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_528 : treeBlock 528 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_536 : treeBlock 536 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_544 : treeBlock 544 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_552 : treeBlock 552 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_560 : treeBlock 560 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_568 : treeBlock 568 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_576 : treeBlock 576 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_584 : treeBlock 584 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_592 : treeBlock 592 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_600 : treeBlock 600 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_608 : treeBlock 608 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_616 : treeBlock 616 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_624 : treeBlock 624 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_632 : treeBlock 632 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_640 : treeBlock 640 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_648 : treeBlock 648 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_656 : treeBlock 656 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_664 : treeBlock 664 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_672 : treeBlock 672 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_680 : treeBlock 680 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_688 : treeBlock 688 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_696 : treeBlock 696 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_704 : treeBlock 704 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_712 : treeBlock 712 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_720 : treeBlock 720 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_728 : treeBlock 728 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_736 : treeBlock 736 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_744 : treeBlock 744 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_752 : treeBlock 752 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_760 : treeBlock 760 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_768 : treeBlock 768 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_776 : treeBlock 776 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_784 : treeBlock 784 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_792 : treeBlock 792 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_800 : treeBlock 800 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_808 : treeBlock 808 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_816 : treeBlock 816 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_824 : treeBlock 824 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_832 : treeBlock 832 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_840 : treeBlock 840 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_848 : treeBlock 848 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_856 : treeBlock 856 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_864 : treeBlock 864 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_872 : treeBlock 872 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_880 : treeBlock 880 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_888 : treeBlock 888 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_896 : treeBlock 896 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_904 : treeBlock 904 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_912 : treeBlock 912 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_920 : treeBlock 920 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_928 : treeBlock 928 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_936 : treeBlock 936 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_944 : treeBlock 944 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_952 : treeBlock 952 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_960 : treeBlock 960 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_968 : treeBlock 968 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_976 : treeBlock 976 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_984 : treeBlock 984 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_992 : treeBlock 992 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1000 : treeBlock 1000 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1008 : treeBlock 1008 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1016 : treeBlock 1016 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1024 : treeBlock 1024 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1032 : treeBlock 1032 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1040 : treeBlock 1040 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1048 : treeBlock 1048 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1056 : treeBlock 1056 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1064 : treeBlock 1064 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1072 : treeBlock 1072 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1080 : treeBlock 1080 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1088 : treeBlock 1088 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1096 : treeBlock 1096 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1104 : treeBlock 1104 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1112 : treeBlock 1112 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1120 : treeBlock 1120 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1128 : treeBlock 1128 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1136 : treeBlock 1136 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1144 : treeBlock 1144 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1152 : treeBlock 1152 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1160 : treeBlock 1160 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1168 : treeBlock 1168 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1176 : treeBlock 1176 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1184 : treeBlock 1184 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1192 : treeBlock 1192 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1200 : treeBlock 1200 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1208 : treeBlock 1208 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1216 : treeBlock 1216 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1224 : treeBlock 1224 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1232 : treeBlock 1232 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1240 : treeBlock 1240 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1248 : treeBlock 1248 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1256 : treeBlock 1256 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1264 : treeBlock 1264 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1272 : treeBlock 1272 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1280 : treeBlock 1280 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1288 : treeBlock 1288 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1296 : treeBlock 1296 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1304 : treeBlock 1304 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1312 : treeBlock 1312 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1320 : treeBlock 1320 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1328 : treeBlock 1328 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1336 : treeBlock 1336 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1344 : treeBlock 1344 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1352 : treeBlock 1352 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1360 : treeBlock 1360 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1368 : treeBlock 1368 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1376 : treeBlock 1376 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1384 : treeBlock 1384 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1392 : treeBlock 1392 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1400 : treeBlock 1400 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1408 : treeBlock 1408 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1416 : treeBlock 1416 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1424 : treeBlock 1424 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1432 : treeBlock 1432 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1440 : treeBlock 1440 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1448 : treeBlock 1448 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1456 : treeBlock 1456 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1464 : treeBlock 1464 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1472 : treeBlock 1472 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1480 : treeBlock 1480 8 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_1488 : treeBlock 1488 7 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_0 : treeBlock 0 16 prootCheck = true := @treeBlock_merge 0 8 8 prootCheck prootNodeAll_0 prootNodeAll_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_16 : treeBlock 16 16 prootCheck = true := @treeBlock_merge 16 8 8 prootCheck prootNodeAll_16 prootNodeAll_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_32 : treeBlock 32 16 prootCheck = true := @treeBlock_merge 32 8 8 prootCheck prootNodeAll_32 prootNodeAll_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_48 : treeBlock 48 16 prootCheck = true := @treeBlock_merge 48 8 8 prootCheck prootNodeAll_48 prootNodeAll_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_64 : treeBlock 64 16 prootCheck = true := @treeBlock_merge 64 8 8 prootCheck prootNodeAll_64 prootNodeAll_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_80 : treeBlock 80 16 prootCheck = true := @treeBlock_merge 80 8 8 prootCheck prootNodeAll_80 prootNodeAll_88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_96 : treeBlock 96 16 prootCheck = true := @treeBlock_merge 96 8 8 prootCheck prootNodeAll_96 prootNodeAll_104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_112 : treeBlock 112 16 prootCheck = true := @treeBlock_merge 112 8 8 prootCheck prootNodeAll_112 prootNodeAll_120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_128 : treeBlock 128 16 prootCheck = true := @treeBlock_merge 128 8 8 prootCheck prootNodeAll_128 prootNodeAll_136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_144 : treeBlock 144 16 prootCheck = true := @treeBlock_merge 144 8 8 prootCheck prootNodeAll_144 prootNodeAll_152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_160 : treeBlock 160 16 prootCheck = true := @treeBlock_merge 160 8 8 prootCheck prootNodeAll_160 prootNodeAll_168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_176 : treeBlock 176 16 prootCheck = true := @treeBlock_merge 176 8 8 prootCheck prootNodeAll_176 prootNodeAll_184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_192 : treeBlock 192 16 prootCheck = true := @treeBlock_merge 192 8 8 prootCheck prootNodeAll_192 prootNodeAll_200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_208 : treeBlock 208 16 prootCheck = true := @treeBlock_merge 208 8 8 prootCheck prootNodeAll_208 prootNodeAll_216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_224 : treeBlock 224 16 prootCheck = true := @treeBlock_merge 224 8 8 prootCheck prootNodeAll_224 prootNodeAll_232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_240 : treeBlock 240 16 prootCheck = true := @treeBlock_merge 240 8 8 prootCheck prootNodeAll_240 prootNodeAll_248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_256 : treeBlock 256 16 prootCheck = true := @treeBlock_merge 256 8 8 prootCheck prootNodeAll_256 prootNodeAll_264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_272 : treeBlock 272 16 prootCheck = true := @treeBlock_merge 272 8 8 prootCheck prootNodeAll_272 prootNodeAll_280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_288 : treeBlock 288 16 prootCheck = true := @treeBlock_merge 288 8 8 prootCheck prootNodeAll_288 prootNodeAll_296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_304 : treeBlock 304 16 prootCheck = true := @treeBlock_merge 304 8 8 prootCheck prootNodeAll_304 prootNodeAll_312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_320 : treeBlock 320 16 prootCheck = true := @treeBlock_merge 320 8 8 prootCheck prootNodeAll_320 prootNodeAll_328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_336 : treeBlock 336 16 prootCheck = true := @treeBlock_merge 336 8 8 prootCheck prootNodeAll_336 prootNodeAll_344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_352 : treeBlock 352 16 prootCheck = true := @treeBlock_merge 352 8 8 prootCheck prootNodeAll_352 prootNodeAll_360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_368 : treeBlock 368 16 prootCheck = true := @treeBlock_merge 368 8 8 prootCheck prootNodeAll_368 prootNodeAll_376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_384 : treeBlock 384 16 prootCheck = true := @treeBlock_merge 384 8 8 prootCheck prootNodeAll_384 prootNodeAll_392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_400 : treeBlock 400 16 prootCheck = true := @treeBlock_merge 400 8 8 prootCheck prootNodeAll_400 prootNodeAll_408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_416 : treeBlock 416 16 prootCheck = true := @treeBlock_merge 416 8 8 prootCheck prootNodeAll_416 prootNodeAll_424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_432 : treeBlock 432 16 prootCheck = true := @treeBlock_merge 432 8 8 prootCheck prootNodeAll_432 prootNodeAll_440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_448 : treeBlock 448 16 prootCheck = true := @treeBlock_merge 448 8 8 prootCheck prootNodeAll_448 prootNodeAll_456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_464 : treeBlock 464 16 prootCheck = true := @treeBlock_merge 464 8 8 prootCheck prootNodeAll_464 prootNodeAll_472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_480 : treeBlock 480 16 prootCheck = true := @treeBlock_merge 480 8 8 prootCheck prootNodeAll_480 prootNodeAll_488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_496 : treeBlock 496 16 prootCheck = true := @treeBlock_merge 496 8 8 prootCheck prootNodeAll_496 prootNodeAll_504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_512 : treeBlock 512 16 prootCheck = true := @treeBlock_merge 512 8 8 prootCheck prootNodeAll_512 prootNodeAll_520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_528 : treeBlock 528 16 prootCheck = true := @treeBlock_merge 528 8 8 prootCheck prootNodeAll_528 prootNodeAll_536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_544 : treeBlock 544 16 prootCheck = true := @treeBlock_merge 544 8 8 prootCheck prootNodeAll_544 prootNodeAll_552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_560 : treeBlock 560 16 prootCheck = true := @treeBlock_merge 560 8 8 prootCheck prootNodeAll_560 prootNodeAll_568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_576 : treeBlock 576 16 prootCheck = true := @treeBlock_merge 576 8 8 prootCheck prootNodeAll_576 prootNodeAll_584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_592 : treeBlock 592 16 prootCheck = true := @treeBlock_merge 592 8 8 prootCheck prootNodeAll_592 prootNodeAll_600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_608 : treeBlock 608 16 prootCheck = true := @treeBlock_merge 608 8 8 prootCheck prootNodeAll_608 prootNodeAll_616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_624 : treeBlock 624 16 prootCheck = true := @treeBlock_merge 624 8 8 prootCheck prootNodeAll_624 prootNodeAll_632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_640 : treeBlock 640 16 prootCheck = true := @treeBlock_merge 640 8 8 prootCheck prootNodeAll_640 prootNodeAll_648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_656 : treeBlock 656 16 prootCheck = true := @treeBlock_merge 656 8 8 prootCheck prootNodeAll_656 prootNodeAll_664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_672 : treeBlock 672 16 prootCheck = true := @treeBlock_merge 672 8 8 prootCheck prootNodeAll_672 prootNodeAll_680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_688 : treeBlock 688 16 prootCheck = true := @treeBlock_merge 688 8 8 prootCheck prootNodeAll_688 prootNodeAll_696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_704 : treeBlock 704 16 prootCheck = true := @treeBlock_merge 704 8 8 prootCheck prootNodeAll_704 prootNodeAll_712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_720 : treeBlock 720 16 prootCheck = true := @treeBlock_merge 720 8 8 prootCheck prootNodeAll_720 prootNodeAll_728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_736 : treeBlock 736 16 prootCheck = true := @treeBlock_merge 736 8 8 prootCheck prootNodeAll_736 prootNodeAll_744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_752 : treeBlock 752 16 prootCheck = true := @treeBlock_merge 752 8 8 prootCheck prootNodeAll_752 prootNodeAll_760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_768 : treeBlock 768 16 prootCheck = true := @treeBlock_merge 768 8 8 prootCheck prootNodeAll_768 prootNodeAll_776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_784 : treeBlock 784 16 prootCheck = true := @treeBlock_merge 784 8 8 prootCheck prootNodeAll_784 prootNodeAll_792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_800 : treeBlock 800 16 prootCheck = true := @treeBlock_merge 800 8 8 prootCheck prootNodeAll_800 prootNodeAll_808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_816 : treeBlock 816 16 prootCheck = true := @treeBlock_merge 816 8 8 prootCheck prootNodeAll_816 prootNodeAll_824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_832 : treeBlock 832 16 prootCheck = true := @treeBlock_merge 832 8 8 prootCheck prootNodeAll_832 prootNodeAll_840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_848 : treeBlock 848 16 prootCheck = true := @treeBlock_merge 848 8 8 prootCheck prootNodeAll_848 prootNodeAll_856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_864 : treeBlock 864 16 prootCheck = true := @treeBlock_merge 864 8 8 prootCheck prootNodeAll_864 prootNodeAll_872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_880 : treeBlock 880 16 prootCheck = true := @treeBlock_merge 880 8 8 prootCheck prootNodeAll_880 prootNodeAll_888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_896 : treeBlock 896 16 prootCheck = true := @treeBlock_merge 896 8 8 prootCheck prootNodeAll_896 prootNodeAll_904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_912 : treeBlock 912 16 prootCheck = true := @treeBlock_merge 912 8 8 prootCheck prootNodeAll_912 prootNodeAll_920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_928 : treeBlock 928 16 prootCheck = true := @treeBlock_merge 928 8 8 prootCheck prootNodeAll_928 prootNodeAll_936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_944 : treeBlock 944 16 prootCheck = true := @treeBlock_merge 944 8 8 prootCheck prootNodeAll_944 prootNodeAll_952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_960 : treeBlock 960 16 prootCheck = true := @treeBlock_merge 960 8 8 prootCheck prootNodeAll_960 prootNodeAll_968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_976 : treeBlock 976 16 prootCheck = true := @treeBlock_merge 976 8 8 prootCheck prootNodeAll_976 prootNodeAll_984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_992 : treeBlock 992 16 prootCheck = true := @treeBlock_merge 992 8 8 prootCheck prootNodeAll_992 prootNodeAll_1000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1008 : treeBlock 1008 16 prootCheck = true := @treeBlock_merge 1008 8 8 prootCheck prootNodeAll_1008 prootNodeAll_1016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1024 : treeBlock 1024 16 prootCheck = true := @treeBlock_merge 1024 8 8 prootCheck prootNodeAll_1024 prootNodeAll_1032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1040 : treeBlock 1040 16 prootCheck = true := @treeBlock_merge 1040 8 8 prootCheck prootNodeAll_1040 prootNodeAll_1048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1056 : treeBlock 1056 16 prootCheck = true := @treeBlock_merge 1056 8 8 prootCheck prootNodeAll_1056 prootNodeAll_1064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1072 : treeBlock 1072 16 prootCheck = true := @treeBlock_merge 1072 8 8 prootCheck prootNodeAll_1072 prootNodeAll_1080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1088 : treeBlock 1088 16 prootCheck = true := @treeBlock_merge 1088 8 8 prootCheck prootNodeAll_1088 prootNodeAll_1096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1104 : treeBlock 1104 16 prootCheck = true := @treeBlock_merge 1104 8 8 prootCheck prootNodeAll_1104 prootNodeAll_1112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1120 : treeBlock 1120 16 prootCheck = true := @treeBlock_merge 1120 8 8 prootCheck prootNodeAll_1120 prootNodeAll_1128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1136 : treeBlock 1136 16 prootCheck = true := @treeBlock_merge 1136 8 8 prootCheck prootNodeAll_1136 prootNodeAll_1144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1152 : treeBlock 1152 16 prootCheck = true := @treeBlock_merge 1152 8 8 prootCheck prootNodeAll_1152 prootNodeAll_1160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1168 : treeBlock 1168 16 prootCheck = true := @treeBlock_merge 1168 8 8 prootCheck prootNodeAll_1168 prootNodeAll_1176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1184 : treeBlock 1184 16 prootCheck = true := @treeBlock_merge 1184 8 8 prootCheck prootNodeAll_1184 prootNodeAll_1192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1200 : treeBlock 1200 16 prootCheck = true := @treeBlock_merge 1200 8 8 prootCheck prootNodeAll_1200 prootNodeAll_1208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1216 : treeBlock 1216 16 prootCheck = true := @treeBlock_merge 1216 8 8 prootCheck prootNodeAll_1216 prootNodeAll_1224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1232 : treeBlock 1232 16 prootCheck = true := @treeBlock_merge 1232 8 8 prootCheck prootNodeAll_1232 prootNodeAll_1240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1248 : treeBlock 1248 16 prootCheck = true := @treeBlock_merge 1248 8 8 prootCheck prootNodeAll_1248 prootNodeAll_1256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1264 : treeBlock 1264 16 prootCheck = true := @treeBlock_merge 1264 8 8 prootCheck prootNodeAll_1264 prootNodeAll_1272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1280 : treeBlock 1280 16 prootCheck = true := @treeBlock_merge 1280 8 8 prootCheck prootNodeAll_1280 prootNodeAll_1288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1296 : treeBlock 1296 16 prootCheck = true := @treeBlock_merge 1296 8 8 prootCheck prootNodeAll_1296 prootNodeAll_1304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1312 : treeBlock 1312 16 prootCheck = true := @treeBlock_merge 1312 8 8 prootCheck prootNodeAll_1312 prootNodeAll_1320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1328 : treeBlock 1328 16 prootCheck = true := @treeBlock_merge 1328 8 8 prootCheck prootNodeAll_1328 prootNodeAll_1336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1344 : treeBlock 1344 16 prootCheck = true := @treeBlock_merge 1344 8 8 prootCheck prootNodeAll_1344 prootNodeAll_1352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1360 : treeBlock 1360 16 prootCheck = true := @treeBlock_merge 1360 8 8 prootCheck prootNodeAll_1360 prootNodeAll_1368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1376 : treeBlock 1376 16 prootCheck = true := @treeBlock_merge 1376 8 8 prootCheck prootNodeAll_1376 prootNodeAll_1384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1392 : treeBlock 1392 16 prootCheck = true := @treeBlock_merge 1392 8 8 prootCheck prootNodeAll_1392 prootNodeAll_1400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1408 : treeBlock 1408 16 prootCheck = true := @treeBlock_merge 1408 8 8 prootCheck prootNodeAll_1408 prootNodeAll_1416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1424 : treeBlock 1424 16 prootCheck = true := @treeBlock_merge 1424 8 8 prootCheck prootNodeAll_1424 prootNodeAll_1432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1440 : treeBlock 1440 16 prootCheck = true := @treeBlock_merge 1440 8 8 prootCheck prootNodeAll_1440 prootNodeAll_1448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1456 : treeBlock 1456 16 prootCheck = true := @treeBlock_merge 1456 8 8 prootCheck prootNodeAll_1456 prootNodeAll_1464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_1472 : treeBlock 1472 16 prootCheck = true := @treeBlock_merge 1472 8 8 prootCheck prootNodeAll_1472 prootNodeAll_1480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_0 : treeBlock 0 32 prootCheck = true := @treeBlock_merge 0 16 16 prootCheck prootNodeAll_m1_0 prootNodeAll_m1_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_32 : treeBlock 32 32 prootCheck = true := @treeBlock_merge 32 16 16 prootCheck prootNodeAll_m1_32 prootNodeAll_m1_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_64 : treeBlock 64 32 prootCheck = true := @treeBlock_merge 64 16 16 prootCheck prootNodeAll_m1_64 prootNodeAll_m1_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_96 : treeBlock 96 32 prootCheck = true := @treeBlock_merge 96 16 16 prootCheck prootNodeAll_m1_96 prootNodeAll_m1_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_128 : treeBlock 128 32 prootCheck = true := @treeBlock_merge 128 16 16 prootCheck prootNodeAll_m1_128 prootNodeAll_m1_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_160 : treeBlock 160 32 prootCheck = true := @treeBlock_merge 160 16 16 prootCheck prootNodeAll_m1_160 prootNodeAll_m1_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_192 : treeBlock 192 32 prootCheck = true := @treeBlock_merge 192 16 16 prootCheck prootNodeAll_m1_192 prootNodeAll_m1_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_224 : treeBlock 224 32 prootCheck = true := @treeBlock_merge 224 16 16 prootCheck prootNodeAll_m1_224 prootNodeAll_m1_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_256 : treeBlock 256 32 prootCheck = true := @treeBlock_merge 256 16 16 prootCheck prootNodeAll_m1_256 prootNodeAll_m1_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_288 : treeBlock 288 32 prootCheck = true := @treeBlock_merge 288 16 16 prootCheck prootNodeAll_m1_288 prootNodeAll_m1_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_320 : treeBlock 320 32 prootCheck = true := @treeBlock_merge 320 16 16 prootCheck prootNodeAll_m1_320 prootNodeAll_m1_336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_352 : treeBlock 352 32 prootCheck = true := @treeBlock_merge 352 16 16 prootCheck prootNodeAll_m1_352 prootNodeAll_m1_368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_384 : treeBlock 384 32 prootCheck = true := @treeBlock_merge 384 16 16 prootCheck prootNodeAll_m1_384 prootNodeAll_m1_400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_416 : treeBlock 416 32 prootCheck = true := @treeBlock_merge 416 16 16 prootCheck prootNodeAll_m1_416 prootNodeAll_m1_432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_448 : treeBlock 448 32 prootCheck = true := @treeBlock_merge 448 16 16 prootCheck prootNodeAll_m1_448 prootNodeAll_m1_464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_480 : treeBlock 480 32 prootCheck = true := @treeBlock_merge 480 16 16 prootCheck prootNodeAll_m1_480 prootNodeAll_m1_496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_512 : treeBlock 512 32 prootCheck = true := @treeBlock_merge 512 16 16 prootCheck prootNodeAll_m1_512 prootNodeAll_m1_528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_544 : treeBlock 544 32 prootCheck = true := @treeBlock_merge 544 16 16 prootCheck prootNodeAll_m1_544 prootNodeAll_m1_560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_576 : treeBlock 576 32 prootCheck = true := @treeBlock_merge 576 16 16 prootCheck prootNodeAll_m1_576 prootNodeAll_m1_592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_608 : treeBlock 608 32 prootCheck = true := @treeBlock_merge 608 16 16 prootCheck prootNodeAll_m1_608 prootNodeAll_m1_624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_640 : treeBlock 640 32 prootCheck = true := @treeBlock_merge 640 16 16 prootCheck prootNodeAll_m1_640 prootNodeAll_m1_656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_672 : treeBlock 672 32 prootCheck = true := @treeBlock_merge 672 16 16 prootCheck prootNodeAll_m1_672 prootNodeAll_m1_688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_704 : treeBlock 704 32 prootCheck = true := @treeBlock_merge 704 16 16 prootCheck prootNodeAll_m1_704 prootNodeAll_m1_720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_736 : treeBlock 736 32 prootCheck = true := @treeBlock_merge 736 16 16 prootCheck prootNodeAll_m1_736 prootNodeAll_m1_752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_768 : treeBlock 768 32 prootCheck = true := @treeBlock_merge 768 16 16 prootCheck prootNodeAll_m1_768 prootNodeAll_m1_784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_800 : treeBlock 800 32 prootCheck = true := @treeBlock_merge 800 16 16 prootCheck prootNodeAll_m1_800 prootNodeAll_m1_816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_832 : treeBlock 832 32 prootCheck = true := @treeBlock_merge 832 16 16 prootCheck prootNodeAll_m1_832 prootNodeAll_m1_848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_864 : treeBlock 864 32 prootCheck = true := @treeBlock_merge 864 16 16 prootCheck prootNodeAll_m1_864 prootNodeAll_m1_880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_896 : treeBlock 896 32 prootCheck = true := @treeBlock_merge 896 16 16 prootCheck prootNodeAll_m1_896 prootNodeAll_m1_912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_928 : treeBlock 928 32 prootCheck = true := @treeBlock_merge 928 16 16 prootCheck prootNodeAll_m1_928 prootNodeAll_m1_944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_960 : treeBlock 960 32 prootCheck = true := @treeBlock_merge 960 16 16 prootCheck prootNodeAll_m1_960 prootNodeAll_m1_976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_992 : treeBlock 992 32 prootCheck = true := @treeBlock_merge 992 16 16 prootCheck prootNodeAll_m1_992 prootNodeAll_m1_1008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1024 : treeBlock 1024 32 prootCheck = true := @treeBlock_merge 1024 16 16 prootCheck prootNodeAll_m1_1024 prootNodeAll_m1_1040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1056 : treeBlock 1056 32 prootCheck = true := @treeBlock_merge 1056 16 16 prootCheck prootNodeAll_m1_1056 prootNodeAll_m1_1072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1088 : treeBlock 1088 32 prootCheck = true := @treeBlock_merge 1088 16 16 prootCheck prootNodeAll_m1_1088 prootNodeAll_m1_1104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1120 : treeBlock 1120 32 prootCheck = true := @treeBlock_merge 1120 16 16 prootCheck prootNodeAll_m1_1120 prootNodeAll_m1_1136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1152 : treeBlock 1152 32 prootCheck = true := @treeBlock_merge 1152 16 16 prootCheck prootNodeAll_m1_1152 prootNodeAll_m1_1168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1184 : treeBlock 1184 32 prootCheck = true := @treeBlock_merge 1184 16 16 prootCheck prootNodeAll_m1_1184 prootNodeAll_m1_1200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1216 : treeBlock 1216 32 prootCheck = true := @treeBlock_merge 1216 16 16 prootCheck prootNodeAll_m1_1216 prootNodeAll_m1_1232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1248 : treeBlock 1248 32 prootCheck = true := @treeBlock_merge 1248 16 16 prootCheck prootNodeAll_m1_1248 prootNodeAll_m1_1264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1280 : treeBlock 1280 32 prootCheck = true := @treeBlock_merge 1280 16 16 prootCheck prootNodeAll_m1_1280 prootNodeAll_m1_1296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1312 : treeBlock 1312 32 prootCheck = true := @treeBlock_merge 1312 16 16 prootCheck prootNodeAll_m1_1312 prootNodeAll_m1_1328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1344 : treeBlock 1344 32 prootCheck = true := @treeBlock_merge 1344 16 16 prootCheck prootNodeAll_m1_1344 prootNodeAll_m1_1360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1376 : treeBlock 1376 32 prootCheck = true := @treeBlock_merge 1376 16 16 prootCheck prootNodeAll_m1_1376 prootNodeAll_m1_1392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1408 : treeBlock 1408 32 prootCheck = true := @treeBlock_merge 1408 16 16 prootCheck prootNodeAll_m1_1408 prootNodeAll_m1_1424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1440 : treeBlock 1440 32 prootCheck = true := @treeBlock_merge 1440 16 16 prootCheck prootNodeAll_m1_1440 prootNodeAll_m1_1456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_1472 : treeBlock 1472 23 prootCheck = true := @treeBlock_merge 1472 16 7 prootCheck prootNodeAll_m1_1472 prootNodeAll_1488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_0 : treeBlock 0 64 prootCheck = true := @treeBlock_merge 0 32 32 prootCheck prootNodeAll_m2_0 prootNodeAll_m2_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_64 : treeBlock 64 64 prootCheck = true := @treeBlock_merge 64 32 32 prootCheck prootNodeAll_m2_64 prootNodeAll_m2_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_128 : treeBlock 128 64 prootCheck = true := @treeBlock_merge 128 32 32 prootCheck prootNodeAll_m2_128 prootNodeAll_m2_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_192 : treeBlock 192 64 prootCheck = true := @treeBlock_merge 192 32 32 prootCheck prootNodeAll_m2_192 prootNodeAll_m2_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_256 : treeBlock 256 64 prootCheck = true := @treeBlock_merge 256 32 32 prootCheck prootNodeAll_m2_256 prootNodeAll_m2_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_320 : treeBlock 320 64 prootCheck = true := @treeBlock_merge 320 32 32 prootCheck prootNodeAll_m2_320 prootNodeAll_m2_352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_384 : treeBlock 384 64 prootCheck = true := @treeBlock_merge 384 32 32 prootCheck prootNodeAll_m2_384 prootNodeAll_m2_416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_448 : treeBlock 448 64 prootCheck = true := @treeBlock_merge 448 32 32 prootCheck prootNodeAll_m2_448 prootNodeAll_m2_480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_512 : treeBlock 512 64 prootCheck = true := @treeBlock_merge 512 32 32 prootCheck prootNodeAll_m2_512 prootNodeAll_m2_544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_576 : treeBlock 576 64 prootCheck = true := @treeBlock_merge 576 32 32 prootCheck prootNodeAll_m2_576 prootNodeAll_m2_608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_640 : treeBlock 640 64 prootCheck = true := @treeBlock_merge 640 32 32 prootCheck prootNodeAll_m2_640 prootNodeAll_m2_672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_704 : treeBlock 704 64 prootCheck = true := @treeBlock_merge 704 32 32 prootCheck prootNodeAll_m2_704 prootNodeAll_m2_736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_768 : treeBlock 768 64 prootCheck = true := @treeBlock_merge 768 32 32 prootCheck prootNodeAll_m2_768 prootNodeAll_m2_800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_832 : treeBlock 832 64 prootCheck = true := @treeBlock_merge 832 32 32 prootCheck prootNodeAll_m2_832 prootNodeAll_m2_864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_896 : treeBlock 896 64 prootCheck = true := @treeBlock_merge 896 32 32 prootCheck prootNodeAll_m2_896 prootNodeAll_m2_928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_960 : treeBlock 960 64 prootCheck = true := @treeBlock_merge 960 32 32 prootCheck prootNodeAll_m2_960 prootNodeAll_m2_992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_1024 : treeBlock 1024 64 prootCheck = true := @treeBlock_merge 1024 32 32 prootCheck prootNodeAll_m2_1024 prootNodeAll_m2_1056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_1088 : treeBlock 1088 64 prootCheck = true := @treeBlock_merge 1088 32 32 prootCheck prootNodeAll_m2_1088 prootNodeAll_m2_1120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_1152 : treeBlock 1152 64 prootCheck = true := @treeBlock_merge 1152 32 32 prootCheck prootNodeAll_m2_1152 prootNodeAll_m2_1184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_1216 : treeBlock 1216 64 prootCheck = true := @treeBlock_merge 1216 32 32 prootCheck prootNodeAll_m2_1216 prootNodeAll_m2_1248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_1280 : treeBlock 1280 64 prootCheck = true := @treeBlock_merge 1280 32 32 prootCheck prootNodeAll_m2_1280 prootNodeAll_m2_1312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_1344 : treeBlock 1344 64 prootCheck = true := @treeBlock_merge 1344 32 32 prootCheck prootNodeAll_m2_1344 prootNodeAll_m2_1376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_1408 : treeBlock 1408 64 prootCheck = true := @treeBlock_merge 1408 32 32 prootCheck prootNodeAll_m2_1408 prootNodeAll_m2_1440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_0 : treeBlock 0 128 prootCheck = true := @treeBlock_merge 0 64 64 prootCheck prootNodeAll_m3_0 prootNodeAll_m3_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_128 : treeBlock 128 128 prootCheck = true := @treeBlock_merge 128 64 64 prootCheck prootNodeAll_m3_128 prootNodeAll_m3_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_256 : treeBlock 256 128 prootCheck = true := @treeBlock_merge 256 64 64 prootCheck prootNodeAll_m3_256 prootNodeAll_m3_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_384 : treeBlock 384 128 prootCheck = true := @treeBlock_merge 384 64 64 prootCheck prootNodeAll_m3_384 prootNodeAll_m3_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_512 : treeBlock 512 128 prootCheck = true := @treeBlock_merge 512 64 64 prootCheck prootNodeAll_m3_512 prootNodeAll_m3_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_640 : treeBlock 640 128 prootCheck = true := @treeBlock_merge 640 64 64 prootCheck prootNodeAll_m3_640 prootNodeAll_m3_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_768 : treeBlock 768 128 prootCheck = true := @treeBlock_merge 768 64 64 prootCheck prootNodeAll_m3_768 prootNodeAll_m3_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_896 : treeBlock 896 128 prootCheck = true := @treeBlock_merge 896 64 64 prootCheck prootNodeAll_m3_896 prootNodeAll_m3_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_1024 : treeBlock 1024 128 prootCheck = true := @treeBlock_merge 1024 64 64 prootCheck prootNodeAll_m3_1024 prootNodeAll_m3_1088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_1152 : treeBlock 1152 128 prootCheck = true := @treeBlock_merge 1152 64 64 prootCheck prootNodeAll_m3_1152 prootNodeAll_m3_1216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_1280 : treeBlock 1280 128 prootCheck = true := @treeBlock_merge 1280 64 64 prootCheck prootNodeAll_m3_1280 prootNodeAll_m3_1344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_1408 : treeBlock 1408 87 prootCheck = true := @treeBlock_merge 1408 64 23 prootCheck prootNodeAll_m3_1408 prootNodeAll_m2_1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m5_0 : treeBlock 0 256 prootCheck = true := @treeBlock_merge 0 128 128 prootCheck prootNodeAll_m4_0 prootNodeAll_m4_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m5_256 : treeBlock 256 256 prootCheck = true := @treeBlock_merge 256 128 128 prootCheck prootNodeAll_m4_256 prootNodeAll_m4_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m5_512 : treeBlock 512 256 prootCheck = true := @treeBlock_merge 512 128 128 prootCheck prootNodeAll_m4_512 prootNodeAll_m4_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m5_768 : treeBlock 768 256 prootCheck = true := @treeBlock_merge 768 128 128 prootCheck prootNodeAll_m4_768 prootNodeAll_m4_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m5_1024 : treeBlock 1024 256 prootCheck = true := @treeBlock_merge 1024 128 128 prootCheck prootNodeAll_m4_1024 prootNodeAll_m4_1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m5_1280 : treeBlock 1280 215 prootCheck = true := @treeBlock_merge 1280 128 87 prootCheck prootNodeAll_m4_1280 prootNodeAll_m4_1408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m6_0 : treeBlock 0 512 prootCheck = true := @treeBlock_merge 0 256 256 prootCheck prootNodeAll_m5_0 prootNodeAll_m5_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m6_512 : treeBlock 512 512 prootCheck = true := @treeBlock_merge 512 256 256 prootCheck prootNodeAll_m5_512 prootNodeAll_m5_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m6_1024 : treeBlock 1024 471 prootCheck = true := @treeBlock_merge 1024 256 215 prootCheck prootNodeAll_m5_1024 prootNodeAll_m5_1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m7_0 : treeBlock 0 1024 prootCheck = true := @treeBlock_merge 0 512 512 prootCheck prootNodeAll_m6_0 prootNodeAll_m6_512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m8_0 : treeBlock 0 1495 prootCheck = true := @treeBlock_merge 0 1024 471 prootCheck prootNodeAll_m7_0 prootNodeAll_m6_1024
theorem prootNodeAll : treeBlock 0 1495 prootCheck = true := prootNodeAll_m8_0
theorem prootRoots : dagCheckRoots prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) prootWitnesses (dagRef 1495 prootStates prootMoves prootLinks 0) prootStock 10 = true := prootRootAll
theorem prootKnown : Known prootCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p4a5bLower) p2a5aLower) p1b4aLower) p1b3aLower) p4a5aLower) p0a1bLower) p2b4aLower) p1b5aLower) p2b3aLower) p2b5aLower) p1b2aLower) p0b4aLower) p0b3aLower) p0aLower) p2a5bLower) p2bLower) p0bLower) p5aLower) p3a4aLower) p2aLower) p1bLower) p4aLower) p5bLower) p3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootLower : Lower prootMask prootStock prootGoal 11 := by
  apply lowerDag _ _ _ _ prootAutos _ _ _ prootKnown _ prootRoots prootNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [prootCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

open PEqualNP.CircuitLowerBounds

def exampleCircuit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830811734633088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let target : BitVec 64 := 0xeeeaeae8eeaaea80
  have lower : Lower (fullMask 64) (raw.map BitVec.toNat) target.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  exact hcsLower (n := 6) raw target 11 _ (by decide +kernel) (by decide +kernel) lower t h

end PEqualNP.Outside.V_meta_78374__k11

open PEqualNP.Outside.V_meta_78374__k11 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_78374__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830811734633088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830811734633088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨⟨exampleCircuit, by simp [exampleCircuit, PEqualNP.MetaComplexity.FanInTwo],
    by decide +kernel, by decide +kernel⟩, exactLower⟩
