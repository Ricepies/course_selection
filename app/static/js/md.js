// Register only the Material Web components this app uses.
//
// Importing `all.js` would pull in every component (~8 MB of module graph). We
// import the specific ones, which is both faster and the reason the vendor
// directory is worth having locally.
import '/static/vendor/material-web/button/filled-button.js';
import '/static/vendor/material-web/button/outlined-button.js';
import '/static/vendor/material-web/button/text-button.js';
import '/static/vendor/material-web/textfield/filled-text-field.js';
import '/static/vendor/material-web/textfield/outlined-text-field.js';
import '/static/vendor/material-web/select/filled-select.js';
import '/static/vendor/material-web/select/outlined-select.js';
import '/static/vendor/material-web/select/select-option.js';
import '/static/vendor/material-web/checkbox/checkbox.js';
import '/static/vendor/material-web/labs/card/outlined-card.js';
import '/static/vendor/material-web/labs/card/elevated-card.js';
import '/static/vendor/material-web/labs/card/filled-card.js';
