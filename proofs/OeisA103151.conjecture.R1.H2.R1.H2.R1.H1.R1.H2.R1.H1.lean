import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step OeisA103151.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: for each 300 < m <= 600 with 60m+29 and 30m+11 composite, explicit x, y from a search.

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m h1 h2 h3 h4
  interval_cases m
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 303, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 305, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 308, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 313, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 319, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 320, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 322, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 323, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 325, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨3, 324, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 329, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 330, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 333, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 333, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨2, 339, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨1, 344, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨2, 346, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨3, 346, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 350, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 355, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 357, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 358, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 360, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 361, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 361, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨2, 361, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 364, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 366, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 366, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 369, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 371, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 376, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 381, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 383, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 384, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 384, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 388, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨2, 388, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 391, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨2, 393, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 397, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨1, 403, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 406, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 407, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨3, 407, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨3, 408, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 414, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 414, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 417, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 417, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 424, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 428, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 429, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 432, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 434, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 435, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 438, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨2, 438, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨4, 438, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨7, 436, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 445, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 449, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 449, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 451, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 451, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨2, 451, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 454, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨1, 459, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 465, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 466, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 466, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 473, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 475, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 476, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 477, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 479, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨1, 480, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨2, 482, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨1, 487, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨3, 486, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 493, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 494, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 497, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨1, 498, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 502, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 509, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 509, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 511, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨2, 514, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 517, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨1, 519, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 523, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨2, 526, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 529, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 531, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 537, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 540, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 542, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 544, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 551, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 553, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨4, 553, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 558, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 560, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨3, 562, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 566, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨1, 567, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 569, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 570, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 571, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 571, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 573, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 575, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨1, 578, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨2, 578, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨3, 578, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 583, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨2, 584, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 587, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 588, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨0, 590, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 591, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 592, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 593, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 593, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h4
  · exact absurd (by norm_num) h4
  · exact Or.inl ⟨6, 592, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 600, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
