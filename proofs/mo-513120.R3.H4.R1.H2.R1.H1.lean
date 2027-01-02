import OMAReductions.R_mo_513120_R3_H4_R1_H2_R1

/-!
For 300 < n <= 600, an even n with three distinct odd prime factors is one of
330, 390, 420, 462, 510, 546, 570.  A bottom-up table records losing k for
all k <= 600, unfolding each position once via its prime-factor list; each of
the seven candidates is winning (losing = false), closing the implication.
-/

open OMA.S_mo_513120

private theorem L0 : losing 0 = true := by
  rw [losing]
  simp

private theorem L1 : losing 1 = true := by
  rw [losing]
  simp

private theorem L2 : losing 2 = false := by
  rw [losing]
  simp [L0]

private theorem L3 : losing 3 = false := by
  rw [losing]
  simp [L0]

private theorem L4 : losing 4 = true := by
  rw [losing]
  simp [L2]

private theorem L5 : losing 5 = false := by
  rw [losing]
  simp [L0]

private theorem L6 : losing 6 = false := by
  rw [losing]
  simp [L4, L3]

private theorem L7 : losing 7 = false := by
  rw [losing]
  simp [L0]

private theorem L8 : losing 8 = true := by
  rw [losing]
  simp [L6]

private theorem L9 : losing 9 = true := by
  rw [losing]
  simp [L6]

private theorem L10 : losing 10 = false := by
  rw [losing]
  simp [L8, L5]

private theorem L11 : losing 11 = false := by
  rw [losing]
  simp [L0]

private theorem L12 : losing 12 = false := by
  rw [losing]
  simp [L10, L9]

private theorem L13 : losing 13 = false := by
  rw [losing]
  simp [L0]

private theorem L14 : losing 14 = true := by
  rw [losing]
  simp [L12, L7]

private theorem L15 : losing 15 = true := by
  rw [losing]
  simp [L12, L10]

private theorem L16 : losing 16 = false := by
  rw [losing]
  simp [L14]

private theorem L17 : losing 17 = false := by
  rw [losing]
  simp [L0]

private theorem L18 : losing 18 = false := by
  rw [losing]
  simp [L16, L15]

private theorem L19 : losing 19 = false := by
  rw [losing]
  simp [L0]

private theorem L20 : losing 20 = false := by
  rw [losing]
  simp [L18, L15]

private theorem L21 : losing 21 = false := by
  rw [losing]
  simp [L18, L14]

private theorem L22 : losing 22 = true := by
  rw [losing]
  simp [L20, L11]

private theorem L23 : losing 23 = false := by
  rw [losing]
  simp [L0]

private theorem L24 : losing 24 = false := by
  rw [losing]
  simp [L22, L21]

private theorem L25 : losing 25 = true := by
  rw [losing]
  simp [L20]

private theorem L26 : losing 26 = true := by
  rw [losing]
  simp [L24, L13]

private theorem L27 : losing 27 = true := by
  rw [losing]
  simp [L24]

private theorem L28 : losing 28 = false := by
  rw [losing]
  simp [L26, L21]

private theorem L29 : losing 29 = false := by
  rw [losing]
  simp [L0]

private theorem L30 : losing 30 = false := by
  rw [losing]
  simp [L28, L27, L25]

private theorem L31 : losing 31 = false := by
  rw [losing]
  simp [L0]

private theorem L32 : losing 32 = true := by
  rw [losing]
  simp [L30]

private theorem L33 : losing 33 = false := by
  rw [losing]
  simp [L30, L22]

private theorem L34 : losing 34 = false := by
  rw [losing]
  simp [L32, L17]

private theorem L35 : losing 35 = true := by
  rw [losing]
  simp [L30, L28]

private theorem L36 : losing 36 = true := by
  rw [losing]
  simp [L34, L33]

private theorem L37 : losing 37 = false := by
  rw [losing]
  simp [L0]

private theorem L38 : losing 38 = false := by
  rw [losing]
  simp [L36, L19]

private theorem L39 : losing 39 = false := by
  rw [losing]
  simp [L36, L26]

private theorem L40 : losing 40 = false := by
  rw [losing]
  simp [L38, L35]

private theorem L41 : losing 41 = false := by
  rw [losing]
  simp [L0]

private theorem L42 : losing 42 = false := by
  rw [losing]
  simp [L40, L39, L35]

private theorem L43 : losing 43 = false := by
  rw [losing]
  simp [L0]

private theorem L44 : losing 44 = true := by
  rw [losing]
  simp [L42, L33]

private theorem L45 : losing 45 = true := by
  rw [losing]
  simp [L42, L40]

private theorem L46 : losing 46 = false := by
  rw [losing]
  simp [L44, L23]

private theorem L47 : losing 47 = false := by
  rw [losing]
  simp [L0]

private theorem L48 : losing 48 = false := by
  rw [losing]
  simp [L46, L45]

private theorem L49 : losing 49 = true := by
  rw [losing]
  simp [L42]

private theorem L50 : losing 50 = false := by
  rw [losing]
  simp [L48, L45]

private theorem L51 : losing 51 = true := by
  rw [losing]
  simp [L48, L34]

private theorem L52 : losing 52 = true := by
  rw [losing]
  simp [L50, L39]

private theorem L53 : losing 53 = false := by
  rw [losing]
  simp [L0]

private theorem L54 : losing 54 = false := by
  rw [losing]
  simp [L52, L51]

private theorem L55 : losing 55 = false := by
  rw [losing]
  simp [L50, L44]

private theorem L56 : losing 56 = false := by
  rw [losing]
  simp [L54, L49]

private theorem L57 : losing 57 = true := by
  rw [losing]
  simp [L54, L38]

private theorem L58 : losing 58 = true := by
  rw [losing]
  simp [L56, L29]

private theorem L59 : losing 59 = false := by
  rw [losing]
  simp [L0]

private theorem L60 : losing 60 = false := by
  rw [losing]
  simp [L58, L57, L55]

private theorem L61 : losing 61 = false := by
  rw [losing]
  simp [L0]

private theorem L62 : losing 62 = true := by
  rw [losing]
  simp [L60, L31]

private theorem L63 : losing 63 = true := by
  rw [losing]
  simp [L60, L56]

private theorem L64 : losing 64 = false := by
  rw [losing]
  simp [L62]

private theorem L65 : losing 65 = false := by
  rw [losing]
  simp [L60, L52]

private theorem L66 : losing 66 = false := by
  rw [losing]
  simp [L64, L63, L55]

private theorem L67 : losing 67 = false := by
  rw [losing]
  simp [L0]

private theorem L68 : losing 68 = false := by
  rw [losing]
  simp [L66, L51]

private theorem L69 : losing 69 = true := by
  rw [losing]
  simp [L66, L46]

private theorem L70 : losing 70 = false := by
  rw [losing]
  simp [L68, L65, L63]

private theorem L71 : losing 71 = false := by
  rw [losing]
  simp [L0]

private theorem L72 : losing 72 = false := by
  rw [losing]
  simp [L70, L69]

private theorem L73 : losing 73 = false := by
  rw [losing]
  simp [L0]

private theorem L74 : losing 74 = true := by
  rw [losing]
  simp [L72, L37]

private theorem L75 : losing 75 = true := by
  rw [losing]
  simp [L72, L70]

private theorem L76 : losing 76 = false := by
  rw [losing]
  simp [L74, L57]

private theorem L77 : losing 77 = true := by
  rw [losing]
  simp [L70, L66]

private theorem L78 : losing 78 = false := by
  rw [losing]
  simp [L76, L75, L65]

private theorem L79 : losing 79 = false := by
  rw [losing]
  simp [L0]

private theorem L80 : losing 80 = false := by
  rw [losing]
  simp [L78, L75]

private theorem L81 : losing 81 = true := by
  rw [losing]
  simp [L78]

private theorem L82 : losing 82 = true := by
  rw [losing]
  simp [L80, L41]

private theorem L83 : losing 83 = false := by
  rw [losing]
  simp [L0]

private theorem L84 : losing 84 = false := by
  rw [losing]
  simp [L82, L81, L77]

private theorem L85 : losing 85 = true := by
  rw [losing]
  simp [L80, L68]

private theorem L86 : losing 86 = true := by
  rw [losing]
  simp [L84, L43]

private theorem L87 : losing 87 = false := by
  rw [losing]
  simp [L84, L58]

private theorem L88 : losing 88 = false := by
  rw [losing]
  simp [L86, L77]

private theorem L89 : losing 89 = false := by
  rw [losing]
  simp [L0]

private theorem L90 : losing 90 = false := by
  rw [losing]
  simp [L88, L87, L85]

private theorem L91 : losing 91 = true := by
  rw [losing]
  simp [L84, L78]

private theorem L92 : losing 92 = false := by
  rw [losing]
  simp [L90, L69]

private theorem L93 : losing 93 = false := by
  rw [losing]
  simp [L90, L62]

private theorem L94 : losing 94 = true := by
  rw [losing]
  simp [L92, L47]

private theorem L95 : losing 95 = true := by
  rw [losing]
  simp [L90, L76]

private theorem L96 : losing 96 = false := by
  rw [losing]
  simp [L94, L93]

private theorem L97 : losing 97 = false := by
  rw [losing]
  simp [L0]

private theorem L98 : losing 98 = false := by
  rw [losing]
  simp [L96, L91]

private theorem L99 : losing 99 = true := by
  rw [losing]
  simp [L96, L88]

private theorem L100 : losing 100 = false := by
  rw [losing]
  simp [L98, L95]

private theorem L101 : losing 101 = false := by
  rw [losing]
  simp [L0]

private theorem L102 : losing 102 = false := by
  rw [losing]
  simp [L100, L99, L85]

private theorem L103 : losing 103 = false := by
  rw [losing]
  simp [L0]

private theorem L104 : losing 104 = false := by
  rw [losing]
  simp [L102, L91]

private theorem L105 : losing 105 = true := by
  rw [losing]
  simp [L102, L100, L98]

private theorem L106 : losing 106 = true := by
  rw [losing]
  simp [L104, L53]

private theorem L107 : losing 107 = false := by
  rw [losing]
  simp [L0]

private theorem L108 : losing 108 = false := by
  rw [losing]
  simp [L106, L105]

private theorem L109 : losing 109 = false := by
  rw [losing]
  simp [L0]

private theorem L110 : losing 110 = false := by
  rw [losing]
  simp [L108, L105, L99]

private theorem L111 : losing 111 = false := by
  rw [losing]
  simp [L108, L74]

private theorem L112 : losing 112 = false := by
  rw [losing]
  simp [L110, L105]

private theorem L113 : losing 113 = false := by
  rw [losing]
  simp [L0]

private theorem L114 : losing 114 = false := by
  rw [losing]
  simp [L112, L111, L95]

private theorem L115 : losing 115 = true := by
  rw [losing]
  simp [L110, L92]

private theorem L116 : losing 116 = true := by
  rw [losing]
  simp [L114, L87]

private theorem L117 : losing 117 = true := by
  rw [losing]
  simp [L114, L104]

private theorem L118 : losing 118 = false := by
  rw [losing]
  simp [L116, L59]

private theorem L119 : losing 119 = true := by
  rw [losing]
  simp [L112, L102]

private theorem L120 : losing 120 = false := by
  rw [losing]
  simp [L118, L117, L115]

private theorem L121 : losing 121 = true := by
  rw [losing]
  simp [L110]

private theorem L122 : losing 122 = true := by
  rw [losing]
  simp [L120, L61]

private theorem L123 : losing 123 = false := by
  rw [losing]
  simp [L120, L82]

private theorem L124 : losing 124 = false := by
  rw [losing]
  simp [L122, L93]

private theorem L125 : losing 125 = true := by
  rw [losing]
  simp [L120]

private theorem L126 : losing 126 = false := by
  rw [losing]
  simp [L124, L123, L119]

private theorem L127 : losing 127 = false := by
  rw [losing]
  simp [L0]

private theorem L128 : losing 128 = true := by
  rw [losing]
  simp [L126]

private theorem L129 : losing 129 = false := by
  rw [losing]
  simp [L126, L86]

private theorem L130 : losing 130 = false := by
  rw [losing]
  simp [L128, L125, L117]

private theorem L131 : losing 131 = false := by
  rw [losing]
  simp [L0]

private theorem L132 : losing 132 = false := by
  rw [losing]
  simp [L130, L129, L121]

private theorem L133 : losing 133 = true := by
  rw [losing]
  simp [L126, L114]

private theorem L134 : losing 134 = true := by
  rw [losing]
  simp [L132, L67]

private theorem L135 : losing 135 = true := by
  rw [losing]
  simp [L132, L130]

private theorem L136 : losing 136 = false := by
  rw [losing]
  simp [L134, L119]

private theorem L137 : losing 137 = false := by
  rw [losing]
  simp [L0]

private theorem L138 : losing 138 = false := by
  rw [losing]
  simp [L136, L135, L115]

private theorem L139 : losing 139 = false := by
  rw [losing]
  simp [L0]

private theorem L140 : losing 140 = false := by
  rw [losing]
  simp [L138, L135, L133]

private theorem L141 : losing 141 = false := by
  rw [losing]
  simp [L138, L94]

private theorem L142 : losing 142 = true := by
  rw [losing]
  simp [L140, L71]

private theorem L143 : losing 143 = true := by
  rw [losing]
  simp [L132, L130]

private theorem L144 : losing 144 = false := by
  rw [losing]
  simp [L142, L141]

private theorem L145 : losing 145 = false := by
  rw [losing]
  simp [L140, L116]

private theorem L146 : losing 146 = true := by
  rw [losing]
  simp [L144, L73]

private theorem L147 : losing 147 = true := by
  rw [losing]
  simp [L144, L140]

private theorem L148 : losing 148 = false := by
  rw [losing]
  simp [L146, L111]

private theorem L149 : losing 149 = false := by
  rw [losing]
  simp [L0]

private theorem L150 : losing 150 = false := by
  rw [losing]
  simp [L148, L147, L145]

private theorem L151 : losing 151 = false := by
  rw [losing]
  simp [L0]

private theorem L152 : losing 152 = false := by
  rw [losing]
  simp [L150, L133]

private theorem L153 : losing 153 = true := by
  rw [losing]
  simp [L150, L136]

private theorem L154 : losing 154 = false := by
  rw [losing]
  simp [L152, L147, L143]

private theorem L155 : losing 155 = true := by
  rw [losing]
  simp [L150, L124]

private theorem L156 : losing 156 = false := by
  rw [losing]
  simp [L154, L153, L143]

private theorem L157 : losing 157 = false := by
  rw [losing]
  simp [L0]

private theorem L158 : losing 158 = true := by
  rw [losing]
  simp [L156, L79]

private theorem L159 : losing 159 = false := by
  rw [losing]
  simp [L156, L106]

private theorem L160 : losing 160 = false := by
  rw [losing]
  simp [L158, L155]

private theorem L161 : losing 161 = true := by
  rw [losing]
  simp [L154, L138]

private theorem L162 : losing 162 = true := by
  rw [losing]
  simp [L160, L159]

private theorem L163 : losing 163 = false := by
  rw [losing]
  simp [L0]

private theorem L164 : losing 164 = false := by
  rw [losing]
  simp [L162, L123]

private theorem L165 : losing 165 = false := by
  rw [losing]
  simp [L162, L160, L154]

private theorem L166 : losing 166 = true := by
  rw [losing]
  simp [L164, L83]

private theorem L167 : losing 167 = false := by
  rw [losing]
  simp [L0]

private theorem L168 : losing 168 = false := by
  rw [losing]
  simp [L166, L165, L161]

private theorem L169 : losing 169 = true := by
  rw [losing]
  simp [L156]

private theorem L170 : losing 170 = false := by
  rw [losing]
  simp [L168, L165, L153]

private theorem L171 : losing 171 = true := by
  rw [losing]
  simp [L168, L152]

private theorem L172 : losing 172 = true := by
  rw [losing]
  simp [L170, L129]

private theorem L173 : losing 173 = false := by
  rw [losing]
  simp [L0]

private theorem L174 : losing 174 = false := by
  rw [losing]
  simp [L172, L171, L145]

private theorem L175 : losing 175 = true := by
  rw [losing]
  simp [L170, L168]

private theorem L176 : losing 176 = true := by
  rw [losing]
  simp [L174, L165]

private theorem L177 : losing 177 = true := by
  rw [losing]
  simp [L174, L118]

private theorem L178 : losing 178 = false := by
  rw [losing]
  simp [L176, L89]

private theorem L179 : losing 179 = false := by
  rw [losing]
  simp [L0]

private theorem L180 : losing 180 = false := by
  rw [losing]
  simp [L178, L177, L175]

private theorem L181 : losing 181 = false := by
  rw [losing]
  simp [L0]

private theorem L182 : losing 182 = false := by
  rw [losing]
  simp [L180, L175, L169]

private theorem L183 : losing 183 = false := by
  rw [losing]
  simp [L180, L122]

private theorem L184 : losing 184 = false := by
  rw [losing]
  simp [L182, L161]

private theorem L185 : losing 185 = true := by
  rw [losing]
  simp [L180, L148]

private theorem L186 : losing 186 = false := by
  rw [losing]
  simp [L184, L183, L155]

private theorem L187 : losing 187 = false := by
  rw [losing]
  simp [L176, L170]

private theorem L188 : losing 188 = true := by
  rw [losing]
  simp [L186, L141]

private theorem L189 : losing 189 = true := by
  rw [losing]
  simp [L186, L182]

private theorem L190 : losing 190 = false := by
  rw [losing]
  simp [L188, L185, L171]

private theorem L191 : losing 191 = false := by
  rw [losing]
  simp [L0]

private theorem L192 : losing 192 = false := by
  rw [losing]
  simp [L190, L189]

private theorem L193 : losing 193 = false := by
  rw [losing]
  simp [L0]

private theorem L194 : losing 194 = true := by
  rw [losing]
  simp [L192, L97]

private theorem L195 : losing 195 = true := by
  rw [losing]
  simp [L192, L190, L182]

private theorem L196 : losing 196 = false := by
  rw [losing]
  simp [L194, L189]

private theorem L197 : losing 197 = false := by
  rw [losing]
  simp [L0]

private theorem L198 : losing 198 = false := by
  rw [losing]
  simp [L196, L195, L187]

private theorem L199 : losing 199 = false := by
  rw [losing]
  simp [L0]

private theorem L200 : losing 200 = false := by
  rw [losing]
  simp [L198, L195]

private theorem L201 : losing 201 = false := by
  rw [losing]
  simp [L198, L134]

private theorem L202 : losing 202 = true := by
  rw [losing]
  simp [L200, L101]

private theorem L203 : losing 203 = true := by
  rw [losing]
  simp [L196, L174]

private theorem L204 : losing 204 = false := by
  rw [losing]
  simp [L202, L201, L187]

private theorem L205 : losing 205 = true := by
  rw [losing]
  simp [L200, L164]

private theorem L206 : losing 206 = true := by
  rw [losing]
  simp [L204, L103]

private theorem L207 : losing 207 = true := by
  rw [losing]
  simp [L204, L184]

private theorem L208 : losing 208 = false := by
  rw [losing]
  simp [L206, L195]

private theorem L209 : losing 209 = true := by
  rw [losing]
  simp [L198, L190]

private theorem L210 : losing 210 = false := by
  rw [losing]
  simp [L208, L207, L205, L203]

private theorem L211 : losing 211 = false := by
  rw [losing]
  simp [L0]

private theorem L212 : losing 212 = true := by
  rw [losing]
  simp [L210, L159]

private theorem L213 : losing 213 = false := by
  rw [losing]
  simp [L210, L142]

private theorem L214 : losing 214 = false := by
  rw [losing]
  simp [L212, L107]

private theorem L215 : losing 215 = false := by
  rw [losing]
  simp [L210, L172]

private theorem L216 : losing 216 = true := by
  rw [losing]
  simp [L214, L213]

private theorem L217 : losing 217 = true := by
  rw [losing]
  simp [L210, L186]

private theorem L218 : losing 218 = false := by
  rw [losing]
  simp [L216, L109]

private theorem L219 : losing 219 = false := by
  rw [losing]
  simp [L216, L146]

private theorem L220 : losing 220 = false := by
  rw [losing]
  simp [L218, L215, L209]

private theorem L221 : losing 221 = true := by
  rw [losing]
  simp [L208, L204]

private theorem L222 : losing 222 = false := by
  rw [losing]
  simp [L220, L219, L185]

private theorem L223 : losing 223 = false := by
  rw [losing]
  simp [L0]

private theorem L224 : losing 224 = false := by
  rw [losing]
  simp [L222, L217]

private theorem L225 : losing 225 = true := by
  rw [losing]
  simp [L222, L220]

private theorem L226 : losing 226 = true := by
  rw [losing]
  simp [L224, L113]

private theorem L227 : losing 227 = false := by
  rw [losing]
  simp [L0]

private theorem L228 : losing 228 = false := by
  rw [losing]
  simp [L226, L225, L209]

private theorem L229 : losing 229 = false := by
  rw [losing]
  simp [L0]

private theorem L230 : losing 230 = false := by
  rw [losing]
  simp [L228, L225, L207]

private theorem L231 : losing 231 = true := by
  rw [losing]
  simp [L228, L224, L220]

private theorem L232 : losing 232 = false := by
  rw [losing]
  simp [L230, L203]

private theorem L233 : losing 233 = false := by
  rw [losing]
  simp [L0]

private theorem L234 : losing 234 = false := by
  rw [losing]
  simp [L232, L231, L221]

private theorem L235 : losing 235 = false := by
  rw [losing]
  simp [L230, L188]

private theorem L236 : losing 236 = false := by
  rw [losing]
  simp [L234, L177]

private theorem L237 : losing 237 = false := by
  rw [losing]
  simp [L234, L158]

private theorem L238 : losing 238 = false := by
  rw [losing]
  simp [L236, L231, L221]

private theorem L239 : losing 239 = false := by
  rw [losing]
  simp [L0]

private theorem L240 : losing 240 = true := by
  rw [losing]
  simp [L238, L237, L235]

private theorem L241 : losing 241 = false := by
  rw [losing]
  simp [L0]

private theorem L242 : losing 242 = false := by
  rw [losing]
  simp [L240, L231]

private theorem L243 : losing 243 = false := by
  rw [losing]
  simp [L240]

private theorem L244 : losing 244 = true := by
  rw [losing]
  simp [L242, L183]

private theorem L245 : losing 245 = false := by
  rw [losing]
  simp [L240, L238]

private theorem L246 : losing 246 = false := by
  rw [losing]
  simp [L244, L243, L205]

private theorem L247 : losing 247 = true := by
  rw [losing]
  simp [L234, L228]

private theorem L248 : losing 248 = false := by
  rw [losing]
  simp [L246, L217]

private theorem L249 : losing 249 = false := by
  rw [losing]
  simp [L246, L166]

private theorem L250 : losing 250 = true := by
  rw [losing]
  simp [L248, L245]

private theorem L251 : losing 251 = false := by
  rw [losing]
  simp [L0]

private theorem L252 : losing 252 = false := by
  rw [losing]
  simp [L250, L249, L245]

private theorem L253 : losing 253 = true := by
  rw [losing]
  simp [L242, L230]

private theorem L254 : losing 254 = true := by
  rw [losing]
  simp [L252, L127]

private theorem L255 : losing 255 = false := by
  rw [losing]
  simp [L252, L250, L238]

private theorem L256 : losing 256 = false := by
  rw [losing]
  simp [L254]

private theorem L257 : losing 257 = false := by
  rw [losing]
  simp [L0]

private theorem L258 : losing 258 = true := by
  rw [losing]
  simp [L256, L255, L215]

private theorem L259 : losing 259 = true := by
  rw [losing]
  simp [L252, L222]

private theorem L260 : losing 260 = false := by
  rw [losing]
  simp [L258, L255, L247]

private theorem L261 : losing 261 = false := by
  rw [losing]
  simp [L258, L232]

private theorem L262 : losing 262 = true := by
  rw [losing]
  simp [L260, L131]

private theorem L263 : losing 263 = false := by
  rw [losing]
  simp [L0]

private theorem L264 : losing 264 = false := by
  rw [losing]
  simp [L262, L261, L253]

private theorem L265 : losing 265 = false := by
  rw [losing]
  simp [L260, L212]

private theorem L266 : losing 266 = false := by
  rw [losing]
  simp [L264, L259, L247]

private theorem L267 : losing 267 = true := by
  rw [losing]
  simp [L264, L178]

private theorem L268 : losing 268 = true := by
  rw [losing]
  simp [L266, L201]

private theorem L269 : losing 269 = false := by
  rw [losing]
  simp [L0]

private theorem L270 : losing 270 = false := by
  rw [losing]
  simp [L268, L267, L265]

private theorem L271 : losing 271 = false := by
  rw [losing]
  simp [L0]

private theorem L272 : losing 272 = true := by
  rw [losing]
  simp [L270, L255]

private theorem L273 : losing 273 = true := by
  rw [losing]
  simp [L270, L266, L260]

private theorem L274 : losing 274 = false := by
  rw [losing]
  simp [L272, L137]

private theorem L275 : losing 275 = true := by
  rw [losing]
  simp [L270, L264]

private theorem L276 : losing 276 = false := by
  rw [losing]
  simp [L274, L273, L253]

private theorem L277 : losing 277 = false := by
  rw [losing]
  simp [L0]

private theorem L278 : losing 278 = true := by
  rw [losing]
  simp [L276, L139]

private theorem L279 : losing 279 = true := by
  rw [losing]
  simp [L276, L248]

private theorem L280 : losing 280 = false := by
  rw [losing]
  simp [L278, L275, L273]

private theorem L281 : losing 281 = false := by
  rw [losing]
  simp [L0]

private theorem L282 : losing 282 = false := by
  rw [losing]
  simp [L280, L279, L235]

private theorem L283 : losing 283 = false := by
  rw [losing]
  simp [L0]

private theorem L284 : losing 284 = true := by
  rw [losing]
  simp [L282, L213]

private theorem L285 : losing 285 = true := by
  rw [losing]
  simp [L282, L280, L266]

private theorem L286 : losing 286 = false := by
  rw [losing]
  simp [L284, L275, L273]

private theorem L287 : losing 287 = true := by
  rw [losing]
  simp [L280, L246]

private theorem L288 : losing 288 = false := by
  rw [losing]
  simp [L286, L285]

private theorem L289 : losing 289 = false := by
  rw [losing]
  simp [L272]

private theorem L290 : losing 290 = false := by
  rw [losing]
  simp [L288, L285, L261]

private theorem L291 : losing 291 = false := by
  rw [losing]
  simp [L288, L194]

private theorem L292 : losing 292 = true := by
  rw [losing]
  simp [L290, L219]

private theorem L293 : losing 293 = false := by
  rw [losing]
  simp [L0]

private theorem L294 : losing 294 = false := by
  rw [losing]
  simp [L292, L291, L287]

private theorem L295 : losing 295 = true := by
  rw [losing]
  simp [L290, L236]

private theorem L296 : losing 296 = false := by
  rw [losing]
  simp [L294, L259]

private theorem L297 : losing 297 = true := by
  rw [losing]
  simp [L294, L286]

private theorem L298 : losing 298 = true := by
  rw [losing]
  simp [L296, L149]

private theorem L299 : losing 299 = true := by
  rw [losing]
  simp [L286, L276]

private theorem L300 : losing 300 = false := by
  rw [losing]
  simp [L298, L297, L295]

private theorem L301 : losing 301 = false := by
  rw [losing]
  simp [L294, L258]

private theorem L302 : losing 302 = true := by
  rw [losing]
  simp [L300, L151]

private theorem L303 : losing 303 = false := by
  rw [losing]
  simp [L300, L202]

private theorem L304 : losing 304 = false := by
  rw [losing]
  simp [L302, L285]

private theorem L305 : losing 305 = false := by
  rw [losing]
  simp [L300, L244]

private theorem L306 : losing 306 = true := by
  rw [losing]
  simp [L304, L303, L289]

private theorem L307 : losing 307 = false := by
  rw [losing]
  simp [L0]

private theorem L308 : losing 308 = false := by
  rw [losing]
  simp [L306, L301, L297]

private theorem L309 : losing 309 = false := by
  rw [losing]
  simp [L306, L206]

private theorem L310 : losing 310 = false := by
  rw [losing]
  simp [L308, L305, L279]

private theorem L311 : losing 311 = false := by
  rw [losing]
  simp [L0]

private theorem L312 : losing 312 = false := by
  rw [losing]
  simp [L310, L309, L299]

private theorem L313 : losing 313 = false := by
  rw [losing]
  simp [L0]

private theorem L314 : losing 314 = true := by
  rw [losing]
  simp [L312, L157]

private theorem L315 : losing 315 = true := by
  rw [losing]
  simp [L312, L310, L308]

private theorem L316 : losing 316 = false := by
  rw [losing]
  simp [L314, L237]

private theorem L317 : losing 317 = false := by
  rw [losing]
  simp [L0]

private theorem L318 : losing 318 = false := by
  rw [losing]
  simp [L316, L315, L265]

private theorem L319 : losing 319 = true := by
  rw [losing]
  simp [L308, L290]

private theorem L320 : losing 320 = false := by
  rw [losing]
  simp [L318, L315]

private theorem L321 : losing 321 = true := by
  rw [losing]
  simp [L318, L214]

private theorem L322 : losing 322 = false := by
  rw [losing]
  simp [L320, L315, L299]

private theorem L323 : losing 323 = false := by
  rw [losing]
  simp [L306, L304]

private theorem L324 : losing 324 = false := by
  rw [losing]
  simp [L322, L321]

private theorem L325 : losing 325 = true := by
  rw [losing]
  simp [L320, L312]

private theorem L326 : losing 326 = true := by
  rw [losing]
  simp [L324, L163]

private theorem L327 : losing 327 = true := by
  rw [losing]
  simp [L324, L218]

private theorem L328 : losing 328 = false := by
  rw [losing]
  simp [L326, L287]

private theorem L329 : losing 329 = true := by
  rw [losing]
  simp [L322, L282]

private theorem L330 : losing 330 = false := by
  rw [losing]
  simp [L328, L327, L325, L319]

private theorem L331 : losing 331 = false := by
  rw [losing]
  simp [L0]

private theorem L332 : losing 332 = true := by
  rw [losing]
  simp [L330, L249]

private theorem L333 : losing 333 = true := by
  rw [losing]
  simp [L330, L296]

private theorem L334 : losing 334 = false := by
  rw [losing]
  simp [L332, L167]

private theorem L335 : losing 335 = false := by
  rw [losing]
  simp [L330, L268]

private theorem L336 : losing 336 = false := by
  rw [losing]
  simp [L334, L333, L329]

private theorem L337 : losing 337 = false := by
  rw [losing]
  simp [L0]

private theorem L338 : losing 338 = false := by
  rw [losing]
  simp [L336, L325]

private theorem L339 : losing 339 = false := by
  rw [losing]
  simp [L336, L226]

private theorem L340 : losing 340 = true := by
  rw [losing]
  simp [L338, L335, L323]

private theorem L341 : losing 341 = true := by
  rw [losing]
  simp [L330, L310]

private theorem L342 : losing 342 = false := by
  rw [losing]
  simp [L340, L339, L323]

private theorem L343 : losing 343 = true := by
  rw [losing]
  simp [L336]

private theorem L344 : losing 344 = true := by
  rw [losing]
  simp [L342, L301]

private theorem L345 : losing 345 = false := by
  rw [losing]
  simp [L342, L340, L322]

private theorem L346 : losing 346 = false := by
  rw [losing]
  simp [L344, L173]

private theorem L347 : losing 347 = false := by
  rw [losing]
  simp [L0]

private theorem L348 : losing 348 = false := by
  rw [losing]
  simp [L346, L345, L319]

private theorem L349 : losing 349 = false := by
  rw [losing]
  simp [L0]

private theorem L350 : losing 350 = false := by
  rw [losing]
  simp [L348, L345, L343]

private theorem L351 : losing 351 = true := by
  rw [losing]
  simp [L348, L338]

private theorem L352 : losing 352 = false := by
  rw [losing]
  simp [L350, L341]

private theorem L353 : losing 353 = false := by
  rw [losing]
  simp [L0]

private theorem L354 : losing 354 = false := by
  rw [losing]
  simp [L352, L351, L295]

private theorem L355 : losing 355 = false := by
  rw [losing]
  simp [L350, L284]

private theorem L356 : losing 356 = false := by
  rw [losing]
  simp [L354, L267]

private theorem L357 : losing 357 = false := by
  rw [losing]
  simp [L354, L350, L340]

private theorem L358 : losing 358 = true := by
  rw [losing]
  simp [L356, L179]

private theorem L359 : losing 359 = false := by
  rw [losing]
  simp [L0]

private theorem L360 : losing 360 = false := by
  rw [losing]
  simp [L358, L357, L355]

private theorem L361 : losing 361 = true := by
  rw [losing]
  simp [L342]

private theorem L362 : losing 362 = true := by
  rw [losing]
  simp [L360, L181]

private theorem L363 : losing 363 = true := by
  rw [losing]
  simp [L360, L352]

private theorem L364 : losing 364 = false := by
  rw [losing]
  simp [L362, L357, L351]

private theorem L365 : losing 365 = false := by
  rw [losing]
  simp [L360, L292]

private theorem L366 : losing 366 = false := by
  rw [losing]
  simp [L364, L363, L305]

private theorem L367 : losing 367 = false := by
  rw [losing]
  simp [L0]

private theorem L368 : losing 368 = true := by
  rw [losing]
  simp [L366, L345]

private theorem L369 : losing 369 = true := by
  rw [losing]
  simp [L366, L328]

private theorem L370 : losing 370 = false := by
  rw [losing]
  simp [L368, L365, L333]

private theorem L371 : losing 371 = true := by
  rw [losing]
  simp [L364, L318]

private theorem L372 : losing 372 = false := by
  rw [losing]
  simp [L370, L369, L341]

private theorem L373 : losing 373 = false := by
  rw [losing]
  simp [L0]

private theorem L374 : losing 374 = false := by
  rw [losing]
  simp [L372, L363, L357]

private theorem L375 : losing 375 = true := by
  rw [losing]
  simp [L372, L370]

private theorem L376 : losing 376 = false := by
  rw [losing]
  simp [L374, L329]

private theorem L377 : losing 377 = true := by
  rw [losing]
  simp [L364, L348]

private theorem L378 : losing 378 = false := by
  rw [losing]
  simp [L376, L375, L371]

private theorem L379 : losing 379 = false := by
  rw [losing]
  simp [L0]

private theorem L380 : losing 380 = false := by
  rw [losing]
  simp [L378, L375, L361]

private theorem L381 : losing 381 = false := by
  rw [losing]
  simp [L378, L254]

private theorem L382 : losing 382 = true := by
  rw [losing]
  simp [L380, L191]

private theorem L383 : losing 383 = false := by
  rw [losing]
  simp [L0]

private theorem L384 : losing 384 = false := by
  rw [losing]
  simp [L382, L381]

private theorem L385 : losing 385 = true := by
  rw [losing]
  simp [L380, L378, L374]

private theorem L386 : losing 386 = true := by
  rw [losing]
  simp [L384, L193]

private theorem L387 : losing 387 = false := by
  rw [losing]
  simp [L384, L344]

private theorem L388 : losing 388 = false := by
  rw [losing]
  simp [L386, L291]

private theorem L389 : losing 389 = false := by
  rw [losing]
  simp [L0]

private theorem L390 : losing 390 = false := by
  rw [losing]
  simp [L388, L387, L385, L377]

private theorem L391 : losing 391 = false := by
  rw [losing]
  simp [L374, L368]

private theorem L392 : losing 392 = false := by
  rw [losing]
  simp [L390, L385]

private theorem L393 : losing 393 = false := by
  rw [losing]
  simp [L390, L262]

private theorem L394 : losing 394 = true := by
  rw [losing]
  simp [L392, L197]

private theorem L395 : losing 395 = true := by
  rw [losing]
  simp [L390, L316]

private theorem L396 : losing 396 = false := by
  rw [losing]
  simp [L394, L393, L385]

private theorem L397 : losing 397 = false := by
  rw [losing]
  simp [L0]

private theorem L398 : losing 398 = true := by
  rw [losing]
  simp [L396, L199]

private theorem L399 : losing 399 = true := by
  rw [losing]
  simp [L396, L392, L380]

private theorem L400 : losing 400 = false := by
  rw [losing]
  simp [L398, L395]

private theorem L401 : losing 401 = false := by
  rw [losing]
  simp [L0]

private theorem L402 : losing 402 = false := by
  rw [losing]
  simp [L400, L399, L335]

private theorem L403 : losing 403 = true := by
  rw [losing]
  simp [L390, L372]

private theorem L404 : losing 404 = true := by
  rw [losing]
  simp [L402, L303]

private theorem L405 : losing 405 = true := by
  rw [losing]
  simp [L402, L400]

private theorem L406 : losing 406 = false := by
  rw [losing]
  simp [L404, L399, L377]

private theorem L407 : losing 407 = true := by
  rw [losing]
  simp [L396, L370]

private theorem L408 : losing 408 = false := by
  rw [losing]
  simp [L406, L405, L391]

private theorem L409 : losing 409 = false := by
  rw [losing]
  simp [L0]

private theorem L410 : losing 410 = false := by
  rw [losing]
  simp [L408, L405, L369]

private theorem L411 : losing 411 = true := by
  rw [losing]
  simp [L408, L274]

private theorem L412 : losing 412 = true := by
  rw [losing]
  simp [L410, L309]

private theorem L413 : losing 413 = true := by
  rw [losing]
  simp [L406, L354]

private theorem L414 : losing 414 = false := by
  rw [losing]
  simp [L412, L411, L391]

private theorem L415 : losing 415 = false := by
  rw [losing]
  simp [L410, L332]

private theorem L416 : losing 416 = false := by
  rw [losing]
  simp [L414, L403]

private theorem L417 : losing 417 = false := by
  rw [losing]
  simp [L414, L278]

private theorem L418 : losing 418 = false := by
  rw [losing]
  simp [L416, L407, L399]

private theorem L419 : losing 419 = false := by
  rw [losing]
  simp [L0]

private theorem L420 : losing 420 = false := by
  rw [losing]
  simp [L418, L417, L415, L413]

private theorem L421 : losing 421 = false := by
  rw [losing]
  simp [L0]

private theorem L422 : losing 422 = true := by
  rw [losing]
  simp [L420, L211]

private theorem L423 : losing 423 = true := by
  rw [losing]
  simp [L420, L376]

private theorem L424 : losing 424 = false := by
  rw [losing]
  simp [L422, L371]

private theorem L425 : losing 425 = true := by
  rw [losing]
  simp [L420, L408]

private theorem L426 : losing 426 = false := by
  rw [losing]
  simp [L424, L423, L355]

private theorem L427 : losing 427 = true := by
  rw [losing]
  simp [L420, L366]

private theorem L428 : losing 428 = false := by
  rw [losing]
  simp [L426, L321]

private theorem L429 : losing 429 = true := by
  rw [losing]
  simp [L426, L418, L416]

private theorem L430 : losing 430 = false := by
  rw [losing]
  simp [L428, L425, L387]

private theorem L431 : losing 431 = false := by
  rw [losing]
  simp [L0]

private theorem L432 : losing 432 = false := by
  rw [losing]
  simp [L430, L429]

private theorem L433 : losing 433 = false := by
  rw [losing]
  simp [L0]

private theorem L434 : losing 434 = false := by
  rw [losing]
  simp [L432, L427, L403]

private theorem L435 : losing 435 = true := by
  rw [losing]
  simp [L432, L430, L406]

private theorem L436 : losing 436 = false := by
  rw [losing]
  simp [L434, L327]

private theorem L437 : losing 437 = true := by
  rw [losing]
  simp [L418, L414]

private theorem L438 : losing 438 = false := by
  rw [losing]
  simp [L436, L435, L365]

private theorem L439 : losing 439 = false := by
  rw [losing]
  simp [L0]

private theorem L440 : losing 440 = false := by
  rw [losing]
  simp [L438, L435, L429]

private theorem L441 : losing 441 = true := by
  rw [losing]
  simp [L438, L434]

private theorem L442 : losing 442 = false := by
  rw [losing]
  simp [L440, L429, L425]

private theorem L443 : losing 443 = false := by
  rw [losing]
  simp [L0]

private theorem L444 : losing 444 = false := by
  rw [losing]
  simp [L442, L441, L407]

private theorem L445 : losing 445 = true := by
  rw [losing]
  simp [L440, L356]

private theorem L446 : losing 446 = true := by
  rw [losing]
  simp [L444, L223]

private theorem L447 : losing 447 = false := by
  rw [losing]
  simp [L444, L298]

private theorem L448 : losing 448 = false := by
  rw [losing]
  simp [L446, L441]

private theorem L449 : losing 449 = false := by
  rw [losing]
  simp [L0]

private theorem L450 : losing 450 = false := by
  rw [losing]
  simp [L448, L447, L445]

private theorem L451 : losing 451 = true := by
  rw [losing]
  simp [L440, L410]

private theorem L452 : losing 452 = true := by
  rw [losing]
  simp [L450, L339]

private theorem L453 : losing 453 = false := by
  rw [losing]
  simp [L450, L302]

private theorem L454 : losing 454 = false := by
  rw [losing]
  simp [L452, L227]

private theorem L455 : losing 455 = true := by
  rw [losing]
  simp [L450, L448, L442]

private theorem L456 : losing 456 = false := by
  rw [losing]
  simp [L454, L453, L437]

private theorem L457 : losing 457 = false := by
  rw [losing]
  simp [L0]

private theorem L458 : losing 458 = true := by
  rw [losing]
  simp [L456, L229]

private theorem L459 : losing 459 = true := by
  rw [losing]
  simp [L456, L442]

private theorem L460 : losing 460 = false := by
  rw [losing]
  simp [L458, L455, L437]

private theorem L461 : losing 461 = false := by
  rw [losing]
  simp [L0]

private theorem L462 : losing 462 = false := by
  rw [losing]
  simp [L460, L459, L455, L451]

private theorem L463 : losing 463 = false := by
  rw [losing]
  simp [L0]

private theorem L464 : losing 464 = false := by
  rw [losing]
  simp [L462, L435]

private theorem L465 : losing 465 = true := by
  rw [losing]
  simp [L462, L460, L434]

private theorem L466 : losing 466 = true := by
  rw [losing]
  simp [L464, L233]

private theorem L467 : losing 467 = false := by
  rw [losing]
  simp [L0]

private theorem L468 : losing 468 = false := by
  rw [losing]
  simp [L466, L465, L455]

private theorem L469 : losing 469 = true := by
  rw [losing]
  simp [L462, L402]

private theorem L470 : losing 470 = false := by
  rw [losing]
  simp [L468, L465, L423]

private theorem L471 : losing 471 = false := by
  rw [losing]
  simp [L468, L314]

private theorem L472 : losing 472 = false := by
  rw [losing]
  simp [L470, L413]

private theorem L473 : losing 473 = true := by
  rw [losing]
  simp [L462, L430]

private theorem L474 : losing 474 = false := by
  rw [losing]
  simp [L472, L471, L395]

private theorem L475 : losing 475 = true := by
  rw [losing]
  simp [L470, L456]

private theorem L476 : losing 476 = false := by
  rw [losing]
  simp [L474, L469, L459]

private theorem L477 : losing 477 = true := by
  rw [losing]
  simp [L474, L424]

private theorem L478 : losing 478 = true := by
  rw [losing]
  simp [L476, L239]

private theorem L479 : losing 479 = false := by
  rw [losing]
  simp [L0]

private theorem L480 : losing 480 = false := by
  rw [losing]
  simp [L478, L477, L475]

private theorem L481 : losing 481 = true := by
  rw [losing]
  simp [L468, L444]

private theorem L482 : losing 482 = true := by
  rw [losing]
  simp [L480, L241]

private theorem L483 : losing 483 = true := by
  rw [losing]
  simp [L480, L476, L460]

private theorem L484 : losing 484 = false := by
  rw [losing]
  simp [L482, L473]

private theorem L485 : losing 485 = true := by
  rw [losing]
  simp [L480, L388]

private theorem L486 : losing 486 = false := by
  rw [losing]
  simp [L484, L483]

private theorem L487 : losing 487 = false := by
  rw [losing]
  simp [L0]

private theorem L488 : losing 488 = false := by
  rw [losing]
  simp [L486, L427]

private theorem L489 : losing 489 = false := by
  rw [losing]
  simp [L486, L326]

private theorem L490 : losing 490 = false := by
  rw [losing]
  simp [L488, L485, L483]

private theorem L491 : losing 491 = false := by
  rw [losing]
  simp [L0]

private theorem L492 : losing 492 = false := by
  rw [losing]
  simp [L490, L489, L451]

private theorem L493 : losing 493 = true := by
  rw [losing]
  simp [L476, L464]

private theorem L494 : losing 494 = false := by
  rw [losing]
  simp [L492, L481, L475]

private theorem L495 : losing 495 = true := by
  rw [losing]
  simp [L492, L490, L484]

private theorem L496 : losing 496 = false := by
  rw [losing]
  simp [L494, L465]

private theorem L497 : losing 497 = true := by
  rw [losing]
  simp [L490, L426]

private theorem L498 : losing 498 = false := by
  rw [losing]
  simp [L496, L495, L415]

private theorem L499 : losing 499 = false := by
  rw [losing]
  simp [L0]

private theorem L500 : losing 500 = false := by
  rw [losing]
  simp [L498, L495]

private theorem L501 : losing 501 = true := by
  rw [losing]
  simp [L498, L334]

private theorem L502 : losing 502 = true := by
  rw [losing]
  simp [L500, L251]

private theorem L503 : losing 503 = false := by
  rw [losing]
  simp [L0]

private theorem L504 : losing 504 = false := by
  rw [losing]
  simp [L502, L501, L497]

private theorem L505 : losing 505 = false := by
  rw [losing]
  simp [L500, L404]

private theorem L506 : losing 506 = false := by
  rw [losing]
  simp [L504, L495, L483]

private theorem L507 : losing 507 = true := by
  rw [losing]
  simp [L504, L494]

private theorem L508 : losing 508 = true := by
  rw [losing]
  simp [L506, L381]

private theorem L509 : losing 509 = false := by
  rw [losing]
  simp [L0]

private theorem L510 : losing 510 = false := by
  rw [losing]
  simp [L508, L507, L505, L493]

private theorem L511 : losing 511 = true := by
  rw [losing]
  simp [L504, L438]

private theorem L512 : losing 512 = true := by
  rw [losing]
  simp [L510]

private theorem L513 : losing 513 = true := by
  rw [losing]
  simp [L510, L494]

private theorem L514 : losing 514 = false := by
  rw [losing]
  simp [L512, L257]

private theorem L515 : losing 515 = false := by
  rw [losing]
  simp [L510, L412]

private theorem L516 : losing 516 = false := by
  rw [losing]
  simp [L514, L513, L473]

private theorem L517 : losing 517 = true := by
  rw [losing]
  simp [L506, L470]

private theorem L518 : losing 518 = false := by
  rw [losing]
  simp [L516, L511, L481]

private theorem L519 : losing 519 = true := by
  rw [losing]
  simp [L516, L346]

private theorem L520 : losing 520 = false := by
  rw [losing]
  simp [L518, L515, L507]

private theorem L521 : losing 521 = false := by
  rw [losing]
  simp [L0]

private theorem L522 : losing 522 = false := by
  rw [losing]
  simp [L520, L519, L493]

private theorem L523 : losing 523 = false := by
  rw [losing]
  simp [L0]

private theorem L524 : losing 524 = true := by
  rw [losing]
  simp [L522, L393]

private theorem L525 : losing 525 = true := by
  rw [losing]
  simp [L522, L520, L518]

private theorem L526 : losing 526 = false := by
  rw [losing]
  simp [L524, L263]

private theorem L527 : losing 527 = true := by
  rw [losing]
  simp [L510, L496]

private theorem L528 : losing 528 = false := by
  rw [losing]
  simp [L526, L525, L517]

private theorem L529 : losing 529 = true := by
  rw [losing]
  simp [L506]

private theorem L530 : losing 530 = false := by
  rw [losing]
  simp [L528, L525, L477]

private theorem L531 : losing 531 = true := by
  rw [losing]
  simp [L528, L472]

private theorem L532 : losing 532 = false := by
  rw [losing]
  simp [L530, L525, L513]

private theorem L533 : losing 533 = true := by
  rw [losing]
  simp [L520, L492]

private theorem L534 : losing 534 = false := by
  rw [losing]
  simp [L532, L531, L445]

private theorem L535 : losing 535 = true := by
  rw [losing]
  simp [L530, L428]

private theorem L536 : losing 536 = false := by
  rw [losing]
  simp [L534, L469]

private theorem L537 : losing 537 = false := by
  rw [losing]
  simp [L534, L358]

private theorem L538 : losing 538 = true := by
  rw [losing]
  simp [L536, L269]

private theorem L539 : losing 539 = true := by
  rw [losing]
  simp [L532, L528]

private theorem L540 : losing 540 = false := by
  rw [losing]
  simp [L538, L537, L535]

private theorem L541 : losing 541 = false := by
  rw [losing]
  simp [L0]

private theorem L542 : losing 542 = true := by
  rw [losing]
  simp [L540, L271]

private theorem L543 : losing 543 = false := by
  rw [losing]
  simp [L540, L362]

private theorem L544 : losing 544 = false := by
  rw [losing]
  simp [L542, L527]

private theorem L545 : losing 545 = true := by
  rw [losing]
  simp [L540, L436]

private theorem L546 : losing 546 = false := by
  rw [losing]
  simp [L544, L543, L539, L533]

private theorem L547 : losing 547 = false := by
  rw [losing]
  simp [L0]

private theorem L548 : losing 548 = false := by
  rw [losing]
  simp [L546, L411]

private theorem L549 : losing 549 = true := by
  rw [losing]
  simp [L546, L488]

private theorem L550 : losing 550 = false := by
  rw [losing]
  simp [L548, L545, L539]

private theorem L551 : losing 551 = true := by
  rw [losing]
  simp [L532, L522]

private theorem L552 : losing 552 = false := by
  rw [losing]
  simp [L550, L549, L529]

private theorem L553 : losing 553 = true := by
  rw [losing]
  simp [L546, L474]

private theorem L554 : losing 554 = true := by
  rw [losing]
  simp [L552, L277]

private theorem L555 : losing 555 = true := by
  rw [losing]
  simp [L552, L550, L518]

private theorem L556 : losing 556 = false := by
  rw [losing]
  simp [L554, L417]

private theorem L557 : losing 557 = false := by
  rw [losing]
  simp [L0]

private theorem L558 : losing 558 = false := by
  rw [losing]
  simp [L556, L555, L527]

private theorem L559 : losing 559 = true := by
  rw [losing]
  simp [L546, L516]

private theorem L560 : losing 560 = false := by
  rw [losing]
  simp [L558, L555, L553]

private theorem L561 : losing 561 = true := by
  rw [losing]
  simp [L558, L550, L544]

private theorem L562 : losing 562 = true := by
  rw [losing]
  simp [L560, L281]

private theorem L563 : losing 563 = false := by
  rw [losing]
  simp [L0]

private theorem L564 : losing 564 = false := by
  rw [losing]
  simp [L562, L561, L517]

private theorem L565 : losing 565 = false := by
  rw [losing]
  simp [L560, L452]

private theorem L566 : losing 566 = true := by
  rw [losing]
  simp [L564, L283]

private theorem L567 : losing 567 = true := by
  rw [losing]
  simp [L564, L560]

private theorem L568 : losing 568 = false := by
  rw [losing]
  simp [L566, L497]

private theorem L569 : losing 569 = false := by
  rw [losing]
  simp [L0]

private theorem L570 : losing 570 = false := by
  rw [losing]
  simp [L568, L567, L565, L551]

private theorem L571 : losing 571 = false := by
  rw [losing]
  simp [L0]

private theorem L572 : losing 572 = false := by
  rw [losing]
  simp [L570, L561, L559]

private theorem L573 : losing 573 = false := by
  rw [losing]
  simp [L570, L382]

private theorem L574 : losing 574 = false := by
  rw [losing]
  simp [L572, L567, L533]

private theorem L575 : losing 575 = true := by
  rw [losing]
  simp [L570, L552]

private theorem L576 : losing 576 = true := by
  rw [losing]
  simp [L574, L573]

private theorem L577 : losing 577 = false := by
  rw [losing]
  simp [L0]

private theorem L578 : losing 578 = false := by
  rw [losing]
  simp [L576, L561]

private theorem L579 : losing 579 = false := by
  rw [losing]
  simp [L576, L386]

private theorem L580 : losing 580 = false := by
  rw [losing]
  simp [L578, L575, L551]

private theorem L581 : losing 581 = true := by
  rw [losing]
  simp [L574, L498]

private theorem L582 : losing 582 = false := by
  rw [losing]
  simp [L580, L579, L485]

private theorem L583 : losing 583 = true := by
  rw [losing]
  simp [L572, L530]

private theorem L584 : losing 584 = false := by
  rw [losing]
  simp [L582, L511]

private theorem L585 : losing 585 = true := by
  rw [losing]
  simp [L582, L580, L572]

private theorem L586 : losing 586 = true := by
  rw [losing]
  simp [L584, L293]

private theorem L587 : losing 587 = false := by
  rw [losing]
  simp [L0]

private theorem L588 : losing 588 = false := by
  rw [losing]
  simp [L586, L585, L581]

private theorem L589 : losing 589 = true := by
  rw [losing]
  simp [L570, L558]

private theorem L590 : losing 590 = false := by
  rw [losing]
  simp [L588, L585, L531]

private theorem L591 : losing 591 = false := by
  rw [losing]
  simp [L588, L394]

private theorem L592 : losing 592 = false := by
  rw [losing]
  simp [L590, L555]

private theorem L593 : losing 593 = false := by
  rw [losing]
  simp [L0]

private theorem L594 : losing 594 = false := by
  rw [losing]
  simp [L592, L591, L583]

private theorem L595 : losing 595 = true := by
  rw [losing]
  simp [L590, L588, L578]

private theorem L596 : losing 596 = true := by
  rw [losing]
  simp [L594, L447]

private theorem L597 : losing 597 = false := by
  rw [losing]
  simp [L594, L398]

private theorem L598 : losing 598 = false := by
  rw [losing]
  simp [L596, L585, L575]

private theorem L599 : losing 599 = false := by
  rw [losing]
  simp [L0]

private theorem L600 : losing 600 = false := by
  rw [losing]
  simp [L598, L597, L595]

theorem OMA.solution : OMA.R_mo_513120_R3_H4_R1_H2_R1.H1 := by
  intro n hn1 hn2 heven hcard hdisj
  interval_cases n
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · exact L330
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · exact L390
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · exact L420
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · exact L462
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · exact L510
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · exact L546
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · exact L570
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
  · exact absurd heven (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard; revert hcard; decide
